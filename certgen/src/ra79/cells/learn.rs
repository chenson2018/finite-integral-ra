//! Exhaust the allowed profiles on a connected tree, projecting each
//! exclusion onto one profile before requesting any SAT proofs.
use super::*;

// One four-bit mask per coordinate.
type Row = Vec<u8>;
fn bit(d: i32) -> u8 {
    1 << code(d)
}
fn rows(t: &Layout) -> Vec<Row> {
    let mut rows = vec![vec![]];
    for (i, &b) in t.side.iter().enumerate() {
        let mut next = vec![];
        let blue = bit(b);
        for row in rows {
            for s in [1, 2, blue, 3, 1 | blue, 2 | blue, 3 | blue] {
                let local = t.adj[i].range(..i).all(|&j| {
                    R.iter().all(|&d| {
                        s & bit(d) == 0
                            || row[j] & 3 == 0
                            || (row[j] & 3 == bit(-d)
                                && t.fixed.get(&(i, j)).is_none_or(|&a| a == d))
                    })
                });
                if !local {
                    continue;
                }
                let mut x = row.clone();
                x.push(s);
                let blocked = t.edges.iter().any(|&(u, v)| {
                    v <= i
                        && x[u] & bit(t.side[u]) != 0
                        && x[v] & bit(t.side[v]) != 0
                        && t.comp[u]
                            .union(&t.comp[v])
                            .filter(|&&j| j <= i)
                            .fold(0, |a, &j| a | x[j])
                            & 3
                            == 3
                });
                if blocked {
                    continue;
                }
                if !t.side[i + 1..].contains(&b)
                    && (0..=i).filter(|&j| t.side[j] == b).fold(0, |a, j| a | x[j]) & 3 != 3
                {
                    continue;
                }
                next.push(x);
            }
        }
        rows = next;
    }
    rows
}
fn candidate(t: &Layout, i: usize, x: &Row) -> bool {
    x.iter().enumerate().all(|(j, &s)| {
        let b = t.side[j];
        if t.comp[i].contains(&j) || t.side[i] != b && !t.adj[i].contains(&j) {
            s == bit(b)
        } else if t.side[i] != b {
            s & bit(b) == 0 && t.fixed.get(&(i, j)).is_none_or(|&d| s == bit(d))
        } else {
            true
        }
    })
}
fn compatible(d: i32, s: u8, t: u8) -> bool {
    let legal = |a, b| !BAD.contains(&(d, b, a));
    A.iter()
        .all(|&a| s & bit(a) == 0 || A.iter().any(|&b| t & bit(b) != 0 && legal(a, b)))
        && A.iter()
            .all(|&b| t & bit(b) == 0 || A.iter().any(|&a| s & bit(a) != 0 && legal(a, b)))
}

#[derive(Clone)]
struct Mask(Vec<u64>);
impl Mask {
    fn new(n: usize, mut include: impl FnMut(usize) -> bool) -> Self {
        let mut data = vec![0; n.div_ceil(64)];
        for i in 0..n {
            if include(i) {
                data[i / 64] |= 1 << (i % 64);
            }
        }
        Self(data)
    }
    fn has(&self, i: usize) -> bool {
        self.0[i / 64] & (1 << (i % 64)) != 0
    }
    fn count(&self) -> u32 {
        self.0.iter().map(|w| w.count_ones()).sum()
    }
    fn intersects(&self, b: &Self) -> bool {
        self.0.iter().zip(&b.0).any(|(x, y)| x & y != 0)
    }
    fn and(&self, b: &Self) -> Self {
        Self(self.0.iter().zip(&b.0).map(|(x, y)| x & y).collect())
    }
    fn remove(&mut self, b: &Self) {
        for (x, y) in self.0.iter_mut().zip(&b.0) {
            *x &= !y;
        }
    }
}

// Intersect admissible targets one coordinate at a time.
fn comparisons(rows: &[Row], d: i32) -> Vec<Mask> {
    let mut pairs = vec![Mask::new(rows.len(), |_| true); rows.len()];
    for i in 0..rows[0].len() {
        let allowed: Vec<_> = (0..16)
            .map(|s| {
                let legal: Vec<_> = (0..16).map(|t| compatible(d, s, t)).collect();
                Mask::new(rows.len(), |j| legal[rows[j][i] as usize])
            })
            .collect();
        for (mask, row) in pairs.iter_mut().zip(rows) {
            for (x, y) in mask.0.iter_mut().zip(&allowed[row[i] as usize].0) {
                *x &= y;
            }
        }
    }
    pairs
}

pub(super) type Literal = (usize, i32, bool);
pub(super) type Rule = (Vec<Literal>, bool);
pub(super) fn demands(d: i32) -> Vec<(i32, i32)> {
    R.into_iter()
        .flat_map(|a| R.map(|b| (a, b)))
        .filter(|&(a, b)| !BAD.contains(&(d, b, a)))
        .collect()
}

pub(super) fn learn(t: &Layout) -> Result<(usize, Vec<Rule>)> {
    let rows = rows(t);
    let n = rows.len();
    let groups: Vec<_> = (0..t.side.len())
        .map(|i| Mask::new(n, |j| candidate(t, i, &rows[j])))
        .collect();
    let pairs = A.map(|d| comparisons(&rows, d));
    let mut live = Mask::new(n, |_| true);
    let mut literals = vec![];
    for (j, &b) in t.side.iter().enumerate() {
        for d in [1, -1, b] {
            for v in [false, true] {
                literals.push(((j, d, v), Mask::new(n, |x| (rows[x][j] & bit(d) != 0) == v)));
            }
        }
    }
    let mut rules = vec![];
    let mut witness = false;
    loop {
        if let Some(i) = groups.iter().position(|g| !g.intersects(&live)) {
            return Ok((i, rules));
        }
        let mut blocked = vec![];
        for ((j, d, v), bits) in &literals {
            if !v {
                continue;
            }
            let targets = groups[*j].and(&live);
            let needs = if witness { demands(*d) } else { vec![] };
            let mask = Mask::new(n, |x| {
                if !live.has(x) || !bits.has(x) {
                    return false;
                }
                let possible = &pairs[code(*d)][x];
                if needs.is_empty() {
                    return !possible.intersects(&targets);
                }
                for (word, (p, q)) in possible.0.iter().zip(&targets.0).enumerate() {
                    let mut candidates = p & q;
                    while candidates != 0 {
                        let y = word * 64 + candidates.trailing_zeros() as usize;
                        candidates &= candidates - 1;
                        if needs.iter().all(|&(a, b)| {
                            let left = &pairs[code(a)][x].0;
                            let right = &pairs[code(b)][y].0;
                            (0..left.len()).any(|i| left[i] & right[i] & live.0[i] != 0)
                        }) {
                            return false;
                        }
                    }
                }
                true
            });
            if mask.count() > 0 {
                blocked.push(((*j, *d, true), bits, mask));
            }
        }
        if blocked.is_empty() && witness {
            bail!("surviving path profiles")
        }
        blocked.sort_by_key(|(_, _, m)| std::cmp::Reverse(m.count()));
        let mut left = live.clone();
        'labels: for (target, bits, mask) in blocked {
            let available = bits.and(&live);
            let mut avoid = available.clone();
            avoid.remove(&mask);
            let mut hits = mask.and(&left);
            while hits.count() > 0 {
                // Pick the first maximum in label order. Delete redundant
                // literals in reverse order before recording the exclusion.
                let (mut banned, mut good) = (avoid.clone(), hits.clone());
                let mut cube = vec![];
                while banned.count() > 0 {
                    let (_, best) = literals
                        .iter()
                        .enumerate()
                        .map(|(k, (_, v))| {
                            let score =
                                good.and(v).count() * (banned.count() - banned.and(v).count());
                            (score, std::cmp::Reverse(k))
                        })
                        .max()
                        .unwrap();
                    cube.push(best.0);
                    banned = banned.and(&literals[best.0].1);
                    good = good.and(&literals[best.0].1);
                }
                let mut remove = available.clone();
                for k in (0..cube.len()).rev() {
                    let other = cube
                        .iter()
                        .filter(|&&v| v != cube[k])
                        .fold(available.clone(), |m, &v| m.and(&literals[v].1));
                    if other.intersects(&avoid) {
                        remove = remove.and(&literals[cube[k]].1);
                    } else {
                        cube.remove(k);
                    }
                }
                let mut rule = vec![target];
                rule.extend(cube.into_iter().map(|v| literals[v].0));
                rules.push((rule, witness));
                hits.remove(&remove);
                left.remove(&remove);
                if groups.iter().any(|g| !g.intersects(&left)) {
                    break 'labels;
                }
            }
        }
        live = left;
        witness = true;
    }
}
