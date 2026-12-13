//! Reverse unit propagation. Trace each contradiction in dependency order,
//! then discard clauses unreachable from the final empty clause.
use anyhow::{ensure, Result};
use std::fmt::Write;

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

pub fn select(roots: &[Vec<i32>], hints: &[Vec<i32>]) -> Result<(Vec<usize>, Vec<usize>)> {
    let mut ids = trace(roots, hints)?.ids;
    ids.pop();
    let used = ids.split_off(ids.partition_point(|&j| j < roots.len()));
    Ok((ids, used.into_iter().map(|i| i - roots.len()).collect()))
}

pub fn trim(roots: &[Vec<i32>], hints: &[Vec<i32>]) -> Result<(Vec<usize>, String)> {
    let Trace { mut ids, deps } = trace(roots, hints)?;
    let mut index = vec![0; deps.len()];
    let mut lines = String::new();
    for (n, &i) in ids.iter().enumerate() {
        index[i] = n;
        if n > 0 {
            lines.push('\n');
        }
        let row = if i < roots.len() {
            &roots[i][..]
        } else {
            hints.get(i - roots.len()).map_or(&[][..], Vec::as_slice)
        };
        for (k, x) in row.iter().enumerate() {
            if k > 0 {
                lines.push(' ');
            }
            write!(lines, "{x}")?;
        }
        if !deps[i].is_empty() {
            if !row.is_empty() {
                lines.push(' ');
            }
            lines.push('0');
            for &(j, k) in &deps[i] {
                write!(lines, " {} {k}", index[j])?;
            }
        }
    }
    ids.retain(|&j| j < roots.len());
    Ok((ids, lines))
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
        let (ids, steps) = select(&roots, &[vec![1]]).unwrap();
        assert_eq!(ids, [0, 1, 2, 3]);
        assert_eq!(steps, [0]);
        let (used, proof) = trim(&roots, &[vec![1]]).unwrap();
        assert_eq!(used, ids);
        // Each (reason, position) pair resolves all the other literals.
        assert_eq!(proof, "1 2\n1 -2\n-1 3\n-1 -3\n1 0 0 1 1 2\n0 4 0 2 1 3 2");
    }
}
