//! Reverse unit propagation. Trace each contradiction in dependency order,
//! then discard clauses unreachable from the final empty clause.
mod minimize;
use anyhow::{ensure, Context, Result};

const UNKNOWN: usize = usize::MAX;
const ASSUMED: usize = usize::MAX - 1;

// Consecutive slots for a variable and its negation.
fn slot(x: i32) -> usize {
    2 * x.unsigned_abs() as usize + usize::from(x < 0)
}

struct Propagation {
    // A watch on x is visited when -x is assigned.
    watch: Vec<Vec<(usize, usize)>>,
    positions: Vec<[usize; 2]>,
    units: Vec<usize>,
    reason: Vec<usize>,
    hole: Vec<usize>,
    queue: Vec<usize>,
}

impl Propagation {
    fn insert(&mut self, i: usize, row: &[i32]) {
        self.positions.push([0, 1]);
        if row.len() == 1 {
            self.units.push(i);
        } else {
            for (side, &x) in row.iter().take(2).enumerate() {
                self.watch[slot(-x)].push((i, side));
            }
        }
    }

    fn assign(&mut self, x: i32, reason: usize, hole: usize) -> bool {
        if self.reason[slot(-x)] != UNKNOWN {
            return false;
        }
        let k = slot(x);
        if self.reason[k] == UNKNOWN {
            self.reason[k] = reason;
            self.hole[k] = hole;
            self.queue.push(k);
        }
        true
    }

    fn conflict(&mut self, clauses: &[&[i32]], goal: &[i32]) -> Result<usize> {
        for v in self.queue.drain(..) {
            self.reason[v] = UNKNOWN;
        }
        for &x in goal {
            ensure!(self.assign(-x, ASSUMED, 0), "tautological proof hint");
        }
        for j in 0..self.units.len() {
            let i = self.units[j];
            if !self.assign(clauses[i][0], i, 0) {
                return Ok(i);
            }
        }
        let mut cursor = 0;
        while cursor < self.queue.len() {
            let v = self.queue[cursor];
            cursor += 1;
            let mut p = 0;
            while p < self.watch[v].len() {
                let (i, side) = self.watch[v][p];
                let row = clauses[i];
                let other = self.positions[i][1 - side];
                if self.reason[slot(row[other])] == UNKNOWN {
                    if let Some(k) = (0..row.len())
                        .find(|&j| j != other && self.reason[slot(-row[j])] == UNKNOWN)
                    {
                        self.positions[i][side] = k;
                        self.watch[v].swap_remove(p);
                        self.watch[slot(-row[k])].push((i, side));
                        continue;
                    }
                    if !self.assign(row[other], i, other) {
                        return Ok(i);
                    }
                }
                p += 1;
            }
        }
        anyhow::bail!("proof hint failed reverse unit propagation")
    }
}

struct Trace {
    ids: Vec<usize>,
    deps: Vec<Vec<(usize, usize)>>,
}

fn trace(roots: &[Vec<i32>], hints: &[Vec<i32>]) -> Result<Trace> {
    let clauses: Vec<&[i32]> = roots
        .iter()
        .chain(hints)
        .map(Vec::as_slice)
        .chain([&[][..]])
        .collect();
    let bound = clauses
        .iter()
        .flat_map(|c| c.iter())
        .map(|&x| slot(x))
        .max()
        .unwrap_or(0)
        + 2;
    let mut state = Propagation {
        watch: vec![Vec::new(); bound],
        positions: Vec::new(),
        units: Vec::new(),
        reason: vec![UNKNOWN; bound],
        hole: vec![0; bound],
        queue: Vec::new(),
    };
    let mut deps = vec![Vec::new(); clauses.len()];
    let mut seen = vec![UNKNOWN; clauses.len()];
    for (i, &row) in clauses.iter().enumerate() {
        if i >= roots.len() {
            let conflict = state.conflict(&clauses, row)?;
            // A step proves the literal at 'hole' by eliminating all the
            // others. For a contradiction we eliminate every literal.
            let mut pending = vec![(conflict, clauses[conflict].len(), false)];
            while let Some((j, hole, ready)) = pending.pop() {
                if seen[j] == i {
                    continue;
                }
                if ready {
                    seen[j] = i;
                    deps[i].push((j, hole));
                    continue;
                }
                pending.push((j, hole, true));
                for (k, &x) in clauses[j].iter().enumerate() {
                    let v = slot(-x);
                    if k != hole && state.reason[v] < i {
                        pending.push((state.reason[v], state.hole[v], false));
                    }
                }
            }
        }
        state.insert(i, row);
    }
    let mut live = vec![false; clauses.len()];
    live[clauses.len() - 1] = true;
    for i in (roots.len()..clauses.len()).rev() {
        if live[i] {
            for &(j, _) in &deps[i] {
                live[j] = true;
            }
        }
    }
    let ids = (0..clauses.len()).filter(|&i| live[i]).collect();
    Ok(Trace { ids, deps })
}

pub(super) struct Selection {
    pub roots: Vec<usize>,
    pub hints: Vec<usize>,
    pub references: usize,
}

pub(super) fn select(roots: &[Vec<i32>], hints: &[Vec<i32>]) -> Result<Selection> {
    let Trace { mut ids, deps } = trace(roots, hints)?;
    let references = ids.iter().map(|&i| deps[i].len()).sum();
    ids.pop();
    let used = ids.split_off(ids.partition_point(|&j| j < roots.len()));
    Ok(Selection {
        roots: ids,
        hints: used.into_iter().map(|i| i - roots.len()).collect(),
        references,
    })
}

/// Turn a propagation proof into chains of clause references. Reading one
/// chain backwards, start at the conflict and resolve away each propagated
/// literal. The remaining literals are the assumptions actually needed,
/// sometimes a strict subset of the solver's learned clause.
pub fn trim(roots: &[Vec<i32>], hints: &[Vec<i32>]) -> Result<(Vec<usize>, Vec<Vec<usize>>)> {
    let Trace { ids, deps } = trace(roots, hints)?;
    let base = roots.len();
    let mut clauses = roots.to_vec();
    clauses.resize_with(deps.len(), Vec::new);
    let mut chains = vec![Vec::new(); deps.len()];
    for &i in ids.iter().filter(|&&i| i >= base) {
        let (&(conflict, _), reasons) = deps[i].split_last().context("missing conflict")?;
        let chain = &mut chains[i];
        chain.push(conflict);
        let mut row = clauses[conflict].clone();
        for &(j, hole) in reasons.iter().rev() {
            let original = if j < base {
                &roots[j]
            } else {
                &hints[j - base]
            };
            let pivot = original[hole];
            // A stronger conflict may no longer use this reason. Conversely,
            // if the reason no longer needs the pivot, it is itself a conflict.
            if !row.contains(&-pivot) {
                continue;
            }
            if !clauses[j].contains(&pivot) {
                row.clone_from(&clauses[j]);
                chain.clear();
            } else {
                minimize::resolve(&mut row, &clauses[j], pivot);
            }
            chain.push(j);
        }
        let expected = hints.get(i - base).map_or(&[][..], Vec::as_slice);
        ensure!(
            row.iter().all(|x| expected.contains(x)),
            "invalid resolution chain {i}"
        );
        clauses[i] = row;
    }

    // Both strengthening and inlining can disconnect entire subproofs.
    let chains = minimize::run(clauses, chains, base);
    let counts = minimize::uses(&chains, base);
    let mut used = Vec::new();
    let mut steps = Vec::new();
    let mut index = vec![0; chains.len()];
    for i in 0..chains.len() {
        if counts[i] != 0 {
            index[i] = used.len() + steps.len();
            if i < base {
                used.push(i);
            } else {
                steps.push(chains[i].iter().map(|&j| index[j]).collect());
            }
        }
    }
    Ok((used, steps))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_reachable_reasons_survive() {
        // Each pair forces an opposite sign for 1. Neither pair propagates
        // on its own until we learn a unit. The last root is irrelevant.
        let roots = [
            vec![1, 2],
            vec![1, -2],
            vec![-1, 3],
            vec![-1, -3],
            vec![4, 5],
        ];
        assert!(trim(&roots, &[]).is_err());
        let selection = select(&roots, &[vec![1]]).unwrap();
        assert_eq!(selection.references, 5);
        let (ids, steps) = (selection.roots, selection.hints);
        assert_eq!(ids, [0, 1, 2, 3]);
        assert_eq!(steps, [0]);
        let (used, proof) = trim(&roots, &[vec![1]]).unwrap();
        assert_eq!(used, ids);
        // Start with the conflict and work backwards through the reasons.
        assert_eq!(proof, [vec![1, 0], vec![3, 2, 4]]);
    }

    #[test]
    fn stronger_clause_drops_an_unused_reason() {
        // The first pair proves [1] even though the solver asked for [1,4].
        // The unit [-4] is no longer needed to use this result.
        let roots = [vec![1, 2], vec![1, -2], vec![-1, 3], vec![-1, -3], vec![-4]];
        let hints = [vec![1, 4]];
        assert_eq!(select(&roots, &hints).unwrap().roots.len(), 5);
        let (used, proof) = trim(&roots, &hints).unwrap();
        assert_eq!(used, [0, 1, 2, 3]);
        assert_eq!(proof, [vec![1, 0], vec![3, 2, 4]]);
    }

    #[test]
    fn stronger_reason_becomes_the_conflict() {
        // With -1, [1,4] forces 4, and the last two clauses conflict.
        // Once [1,4] strengthens to [1], the conflict occurs immediately.
        let roots = [
            vec![1, 2],
            vec![-2, 3],
            vec![-3, 6],
            vec![-3, -6],
            vec![-1],
            vec![-4, 5],
            vec![-4, -5],
        ];
        let hints = [vec![1, 4]];
        assert_eq!(select(&roots, &hints).unwrap().roots.len(), 7);
        let (used, proof) = trim(&roots, &hints).unwrap();
        assert_eq!(used, [0, 1, 2, 3, 4]);
        // The stronger unit is needed just once, so its derivation can
        // now be folded into the final contradiction.
        assert_eq!(proof, [vec![3, 2, 1, 0, 4]]);
    }
}
