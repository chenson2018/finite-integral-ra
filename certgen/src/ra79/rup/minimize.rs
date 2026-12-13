//! Shorten the resolution chains sent to Lean. Clause i is proved by
//! chains[i], with empty chains for the initial premises. New clauses are
//! inserted before their first use so the numbering stays topological.
use super::{slot, UNKNOWN};
use crate::ra79::Clauses;
use std::cmp::Reverse;
use std::collections::HashMap;

type Chains = Vec<Vec<usize>>;

pub(super) fn resolve(row: &mut Vec<i32>, reason: &[i32], pivot: i32) {
    row.retain(|&x| x != -pivot);
    for &x in reason {
        if x != pivot && !row.contains(&x) {
            row.push(x);
        }
    }
}

// A clause derived by contradiction need not propagate when substituted
// for one of its uses. Try the combined premises locally, keeping just the
// reasons that lead to the conflict. Reuse the assignment across attempts.
fn replay(
    clauses: &[Vec<i32>],
    goal: &[i32],
    ids: &[usize],
    known: &mut [bool],
) -> Option<Vec<usize>> {
    let mut trail = Vec::new();
    for &x in goal {
        known[slot(-x)] = true;
    }
    let conflict = 'search: loop {
        let old = trail.len();
        'next: for &id in ids.iter().rev() {
            let mut open = None;
            for &x in &clauses[id] {
                if known[slot(x)] {
                    continue 'next;
                }
                if !known[slot(-x)] {
                    if open.is_some() {
                        continue 'next;
                    }
                    open = Some(x);
                }
            }
            let Some(x) = open else {
                break 'search Some(id);
            };
            known[slot(x)] = true;
            trail.push((x, id));
        }
        if trail.len() == old {
            break None;
        }
    };
    for &x in goal {
        known[slot(-x)] = false;
    }
    for &(x, _) in &trail {
        known[slot(x)] = false;
    }
    let id = conflict?;
    let mut chain = vec![id];
    let mut row = clauses[id].clone();
    for (pivot, j) in trail.into_iter().rev() {
        if row.contains(&-pivot) {
            resolve(&mut row, &clauses[j], pivot);
            chain.push(j);
        }
    }
    // Later uses expect precisely this clause, including the pivot.
    (row.len() == goal.len() && row.iter().all(|x| goal.contains(x))).then_some(chain)
}

pub(super) fn uses(chains: &[Vec<usize>], base: usize) -> Vec<usize> {
    let mut counts = vec![0; chains.len()];
    counts[chains.len() - 1] = 1;
    for i in (base..chains.len()).rev() {
        if counts[i] != 0 {
            for &j in &chains[i] {
                counts[j] += 1;
            }
        }
    }
    counts
}

fn inline(clauses: &[Vec<i32>], chains: &mut [Vec<usize>], base: usize, bound: usize) {
    let counts = uses(chains, base);
    let mut known = vec![false; bound];
    for i in base..chains.len() {
        if counts[i] == 0 {
            continue;
        }
        let mut chain = chains[i].clone();
        for &id in &chains[i] {
            if id < base || counts[id] != 1 || !chain.contains(&id) {
                continue;
            }
            let mut combined = Vec::with_capacity(chain.len() + chains[id].len());
            for &j in &chain {
                if j == id {
                    combined.extend_from_slice(&chains[id]);
                } else {
                    combined.push(j);
                }
            }
            if let Some(shorter) = replay(clauses, &clauses[i], &combined, &mut known) {
                chain = shorter;
            }
        }
        chains[i] = chain;
    }
}

// A chain starts at the conflict. If a reason at position b supplies a
// literal to exactly one earlier clause a, resolve a and b separately.
// Their resolvent can replace a, and b is no longer needed in this chain.
// If a second clause needs the same literal, this substitution is invalid.
fn share(
    clauses: &mut Clauses,
    chains: &mut Chains,
    base: usize,
    bound: usize,
    minimum: usize,
) -> bool {
    let mut source = vec![(UNKNOWN, UNKNOWN); bound];
    let mut frequency = HashMap::new();
    let mut pairs = vec![Vec::new(); chains.len()];
    for (i, chain) in chains.iter().enumerate().skip(base) {
        if chain.len() < 3 {
            continue;
        }
        for (b, &id) in chain.iter().enumerate() {
            for &x in &clauses[id] {
                let (stamp, a) = source[slot(-x)];
                if stamp == i && a != UNKNOWN {
                    *frequency.entry((chain[a], id)).or_insert(0usize) += 1;
                    pairs[i].push((a, b, x));
                }
                let entry = &mut source[slot(x)];
                *entry = (i, if entry.0 == i { UNKNOWN } else { b });
            }
        }
    }
    if !frequency.values().any(|&n| n >= minimum) {
        return false;
    }

    let mut cache = HashMap::new();
    let mut index: Vec<_> = (0..base).collect();
    let mut new_chains = vec![Vec::new(); base];
    let mut rows = clauses[..base].to_vec();
    for (i, chain) in chains.iter().enumerate().skip(base) {
        let mut output: Vec<_> = chain.iter().map(|&j| index[j]).collect();
        // Use disjoint pairs, preferring the most frequently repeated.
        let count = |&(a, b, _): &(usize, usize, i32)| frequency[&(chain[a], chain[b])];
        pairs[i].retain(|p| count(p) >= minimum);
        pairs[i].sort_by_key(|p| Reverse(count(p)));
        let mut busy = vec![false; chain.len()];
        for &(a, b, pivot) in &pairs[i] {
            if busy[a] || busy[b] {
                continue;
            }
            let key = (output[a], output[b]);
            output[a] = *cache.entry(key).or_insert_with(|| {
                let mut row = rows[key.0].clone();
                resolve(&mut row, &rows[key.1], pivot);
                rows.push(row);
                new_chains.push(vec![key.0, key.1]);
                rows.len() - 1
            });
            output[b] = UNKNOWN;
            busy[a] = true;
            busy[b] = true;
        }
        index.push(rows.len());
        output.retain(|&id| id != UNKNOWN);
        new_chains.push(output);
        rows.push(std::mem::take(&mut clauses[i]));
    }
    *clauses = rows;
    *chains = new_chains;
    true
}

pub(super) fn run(mut clauses: Clauses, mut chains: Chains, base: usize) -> Chains {
    let bound = clauses
        .iter()
        .flatten()
        .map(|&x| slot(x))
        .max()
        .unwrap_or(0)
        + 2;
    inline(&clauses, &mut chains, base, bound);
    // Ignore dead deductions when measuring how often a pair occurs.
    let counts = uses(&chains, base);
    for (chain, count) in chains.iter_mut().zip(counts) {
        if count == 0 {
            chain.clear();
        }
    }
    // Each shared result costs a new Lean let-binding. Reserve these for
    // frequent pairs, allowing later passes to reuse earlier results.
    for _ in 0..3 {
        if !share(&mut clauses, &mut chains, base, bound, 64) {
            break;
        }
    }
    chains
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn failed_replay_leaves_the_assignment_clean() {
        // The four clauses together are contradictory but need a case
        // split. Assuming -1 suffices to refute the first two by propagation.
        let clauses = [vec![1, 2], vec![1, -2], vec![-1, 2], vec![-1, -2]];
        let mut known = [false; 8];
        assert!(replay(&clauses, &[], &[0, 1, 2, 3], &mut known).is_none());
        assert!(replay(&clauses, &[1], &[0], &mut known).is_none());
        assert!(!known.contains(&true));
        assert_eq!(
            replay(&clauses, &[1], &[1, 0], &mut known),
            Some(vec![1, 0])
        );
        assert!(!known.contains(&true));
    }

    #[test]
    fn share_across_nonadjacent_reasons() {
        // Both chains use [-1,-2] with [1], in different orders relative
        // to the other reason. Derive [-2] once and reuse it in both.
        let mut rows = vec![
            vec![-1, -2],
            vec![1],
            vec![2, 3],
            vec![2, -3],
            vec![3],
            vec![-3],
            vec![],
        ];
        let mut chains = vec![vec![]; 4];
        chains.extend([vec![0, 2, 1], vec![0, 1, 3], vec![4, 5]]);
        assert!(share(&mut rows, &mut chains, 4, 8, 2));
        assert_eq!(rows[4], [-2]);
        assert_eq!(
            chains[4..],
            [vec![0, 1], vec![4, 2], vec![4, 3], vec![5, 6]]
        );
    }

    #[test]
    fn a_reason_needed_twice_cannot_be_removed() {
        // Both [-1,-2] and [2,-1] require [1]. Combining just one of
        // them with [1] and deleting [1] would leave -1 unresolved.
        let mut rows = vec![vec![-1, -2], vec![1], vec![2, -1], vec![], vec![]];
        let mut chains = vec![vec![], vec![], vec![], vec![0, 2, 1], vec![0, 2, 1]];
        assert!(share(&mut rows, &mut chains, 3, 6, 2));
        assert_eq!(chains[3], [0, 2]);
        assert_eq!(rows[3], [-1]);
        assert_eq!(chains[4], [3, 1]);
        assert_eq!(chains[5], [3, 1]);
    }
}
