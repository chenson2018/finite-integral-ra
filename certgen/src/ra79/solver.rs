//! Keep the part of a Varisat refutation needed to derive the empty clause.
//! Varisat checks the dependencies of learned clauses. The Lean emitter
//! separately reconstructs a propagation trace with the original literal order.
use anyhow::{ensure, Context, Result};
use varisat::{
    checker::{CheckedProofStep, CheckerData, ProofProcessor},
    ExtendFormula, Lit, Solver,
};

#[derive(Default)]
struct Trace {
    // Even a duplicate or tautology gets a slot, so indices agree with
    // the enumeration of input clauses.
    inputs: Vec<u64>,
    learned: Vec<(u64, Vec<i32>, Vec<u64>)>,
}

impl ProofProcessor for Trace {
    fn process_step(&mut self, step: &CheckedProofStep, data: CheckerData) -> Result<()> {
        use CheckedProofStep::*;
        match *step {
            AddClause { id, .. } | DuplicatedClause { id, .. } | TautologicalClause { id, .. } => {
                self.inputs.push(id)
            }
            AtClause {
                id,
                clause,
                propagations,
                ..
            } => {
                let clause = clause
                    .iter()
                    .map(|l| {
                        let var = data
                            .user_from_proof_var(l.var())
                            .context("internal variable in proof")?;
                        Ok(var.lit(l.is_positive()).to_dimacs() as i32)
                    })
                    .collect::<Result<Vec<_>>>()?;
                self.learned.push((id, clause, propagations.to_vec()));
            }
            _ => (),
        }
        Ok(())
    }
}

pub(super) fn solve(roots: &[Vec<i32>]) -> Result<(Vec<usize>, Vec<Vec<i32>>)> {
    let mut trace = Trace::default();
    {
        let mut solver = Solver::new();
        solver.add_proof_processor(&mut trace);
        let mut row = Vec::new();
        for clause in roots {
            row.clear();
            row.extend(clause.iter().map(|&x| Lit::from_dimacs(x as isize)));
            solver.add_clause(&row);
        }
        ensure!(!solver.solve()?, "unexpected satisfying assignment");
        solver.close_proof()?;
    }
    let &(id, ref row, _) = trace.learned.last().context("missing Varisat proof")?;
    ensure!(
        row.is_empty(),
        "Varisat proof did not end with a contradiction"
    );
    ensure!(
        trace.inputs.len() == roots.len(),
        "Varisat recorded {} of {} input clauses",
        trace.inputs.len(),
        roots.len()
    );
    // Input and learned clause IDs share a single increasing counter.
    let mut live = vec![false; id as usize + 1];
    live[id as usize] = true;
    let mut hints = vec![];
    for (i, row, deps) in trace.learned.into_iter().rev() {
        if live[i as usize] {
            if !row.is_empty() {
                hints.push(row);
            }
            for j in deps {
                live[j as usize] = true;
            }
        }
    }
    hints.reverse();
    let used = trace
        .inputs
        .iter()
        .enumerate()
        .filter_map(|(i, &id)| live[id as usize].then_some(i))
        .collect();
    Ok((used, hints))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ra79::rup;

    #[test]
    fn original_numbering_survives_duplicates_and_tautologies() {
        let roots = [
            vec![8, -8],
            vec![7, 3],
            vec![7, 3],
            vec![-7, 3],
            vec![-3, 7],
            vec![-3, -7],
        ];
        let (ids, hints) = solve(&roots).unwrap();
        assert_eq!(ids.len(), 4);
        let selected: Vec<_> = ids.iter().map(|&i| roots[i].clone()).collect();
        assert!(rup::trim(&selected, &hints).is_ok());
    }

    #[test]
    fn satisfiable_formula_has_no_certificate() {
        assert!(solve(&[vec![1, 2], vec![-1, 2]]).is_err());
    }
}
