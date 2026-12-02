//! The search `factor-polar` (see `slow.rs`): a finite representation on the integers modulo
//! 156 for an algebra with four symmetric diversity atoms. For each union `C` of one to four
//! orbits of the multiplicative subgroup ±{1, 17, 23, 55, 61, 77} on the nonzero residues, `D` is
//! the complement of `C + C`, `A` the complement of `D + D`, and `B` the rest; the first
//! colouring whose difference table passes `cayley::is_table` is returned. Found for
//! $2706_{3013}$ by another agent (codex-factor).
use crate::catalog::{Algebra, Cert};
use std::collections::BTreeSet;

const N: usize = 156;
const H: [usize; 6] = [1, 17, 23, 55, 61, 77];
type Mask = [bool; N];

fn complement_sum(set: &Mask) -> Mask {
    let mut out = [true; N];
    out[0] = false;
    let elements: Vec<_> = (1..N).filter(|&x| set[x]).collect();
    for &x in &elements {
        for &y in &elements {
            out[(x + y) % N] = false;
        }
    }
    out
}

fn try_seed(alg: &Algebra, c: &Mask) -> Option<Cert> {
    let d = complement_sum(c);
    let a = complement_sum(&d);
    let mut word = [0; N];
    for x in 1..N {
        word[x] = match (a[x], c[x], d[x]) {
            (true, false, false) => 1,
            (false, false, false) => 2,
            (false, true, false) => 3,
            (false, false, true) => 4,
            _ => return None,
        };
    }
    if (1..=4).any(|color| !word.contains(&color)) {
        return None;
    }
    for x in 0..N {
        let mut found = [[false; 5]; 5];
        for y in 0..N {
            found[word[y]][word[(N + x - y) % N]] = true;
        }
        if (0..5).any(|p| (0..5).any(|q| found[p][q] != alg.ok(p, q, word[x]))) {
            return None;
        }
    }
    let table: Vec<Vec<_>> = (0..N)
        .map(|x| (0..N).map(|y| word[(N + y - x) % N]).collect())
        .collect();
    if !crate::cayley::is_table(alg, &table) {
        return None;
    }
    let rows = table
        .iter()
        .map(|r| r.iter().map(|&v| char::from(b'0' + v as u8)).collect())
        .collect();
    Some(Cert::Table {
        group: "Z156".into(),
        rows,
    })
}

pub fn find(alg: &Algebra) -> Option<Cert> {
    if alg.k != 5 || alg.conv.iter().copied().ne(0..5) {
        return None;
    }
    let orbits: BTreeSet<Vec<_>> = (1..N)
        .map(|x| {
            H.iter()
                .flat_map(|&h| [h * x % N, (N - h) * x % N])
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect()
        })
        .collect();
    let orbits: Vec<_> = orbits.into_iter().collect();
    fn choose(alg: &Algebra, orbits: &[Vec<usize>], todo: usize, seed: &mut Mask) -> Option<Cert> {
        if todo == 0 {
            return try_seed(alg, seed);
        }
        for j in 0..=orbits.len().checked_sub(todo)? {
            for &v in &orbits[j] {
                seed[v] = true;
            }
            if let Some(cert) = choose(alg, &orbits[j + 1..], todo - 1, seed) {
                return Some(cert);
            }
            for &v in &orbits[j] {
                seed[v] = false;
            }
        }
        None
    }
    (1..=4).find_map(|n| choose(alg, &orbits, n, &mut [false; N]))
}
