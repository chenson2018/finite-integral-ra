//! Select roots for the next Glucose pass. Match the FIFO propagation order
//! of compile_rup.trim so that the size comparison counts exactly the clauses
//! (original and learned) that the Lean emitter will keep.
use anyhow::{ensure, Result};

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

    fn assign(&mut self, x: i32, reason: usize) -> bool {
        if self.reason[slot(-x)] != UNKNOWN {
            return false;
        }
        let k = slot(x);
        if self.reason[k] == UNKNOWN {
            self.reason[k] = reason;
            self.queue.push(k);
        }
        true
    }

    fn conflict(&mut self, clauses: &[&[i32]], goal: &[i32]) -> Result<usize> {
        for v in self.queue.drain(..) {
            self.reason[v] = UNKNOWN;
        }
        for &x in goal {
            ensure!(self.assign(-x, ASSUMED), "tautological Glucose hint");
        }
        for j in 0..self.units.len() {
            let i = self.units[j];
            if !self.assign(clauses[i][0], i) {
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
                    if !self.assign(row[other], i) {
                        return Ok(i);
                    }
                }
                p += 1;
            }
        }
        anyhow::bail!("Glucose hint failed reverse unit propagation")
    }
}

pub fn trim(roots: &[Vec<i32>], hints: &[Vec<i32>]) -> Result<(Vec<usize>, Vec<usize>)> {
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
        queue: Vec::new(),
    };
    let mut deps = vec![Vec::new(); clauses.len()];
    let mut seen = vec![UNKNOWN; clauses.len()];
    for (i, &row) in clauses.iter().enumerate() {
        if i >= roots.len() {
            let mut pending = vec![state.conflict(&clauses, row)?];
            while let Some(j) = pending.pop() {
                if seen[j] == i {
                    continue;
                }
                seen[j] = i;
                deps[i].push(j);
                for &x in clauses[j] {
                    let cause = state.reason[slot(-x)];
                    if cause < i {
                        pending.push(cause);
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
            for &j in &deps[i] {
                live[j] = true;
            }
        }
    }
    let ids = (0..roots.len()).filter(|&i| live[i]).collect();
    let used = (0..hints.len())
        .filter(|&i| live[roots.len() + i])
        .collect();
    Ok((ids, used))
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
        let (ids, steps) = trim(&roots, &[vec![1]]).unwrap();
        assert_eq!(ids, [0, 1, 2, 3]);
        assert_eq!(steps, [0]);
    }
}
