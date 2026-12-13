//! Filter the profiles over an anchor. Keep both dense labels for
//! projection and, for each possible label, a bit set of neighbors.
use super::frames::*;
use super::ordinary::*;
use std::collections::HashMap;

// Index a previously excluded board by the subboard remaining
// after two vertices are removed. Store the profiles and link of
// the removed pair in each admissible ordering of that subboard.
pub struct Filter(HashMap<u64, Vec<(usize, usize, u8)>>);
impl Filter {
    pub fn new(lib: &Library, start: usize, end: usize) -> Self {
        fn insert(
            g: &Board,
            i: usize,
            j: usize,
            ord: &mut Map,
            d: &[u32; N],
            k: usize,
            t: &mut Filter,
        ) {
            let n = g.n - 2;
            if k == n {
                let mut p = 0;
                let mut q = 0;
                for l in 0..n {
                    p |= ((g.labels[ord[l] as usize][i] - 1) as usize) << (2 * l);
                    q |= ((g.labels[ord[l] as usize][j] - 1) as usize) << (2 * l);
                }
                t.0.entry(encode(g, &ord[..n]))
                    .or_default()
                    .push((p, q, g.labels[i][j]));
            } else {
                for h in k..n {
                    if d[ord[h] as usize] != d[ord[k] as usize] {
                        break;
                    }
                    ord.swap(k, h);
                    insert(g, i, j, ord, d, k + 1, t);
                    ord.swap(k, h);
                }
            }
        }
        let mut t = Self(HashMap::new());
        for id in start..end {
            let g = lib.board(id);
            for i in 0..g.n {
                for j in i + 1..g.n {
                    let (mut ord, d, _) = sorted(&g, ((1 << g.n) - 1) ^ (1 << i) ^ (1 << j));
                    insert(&g, i, j, &mut ord, &d, 0, &mut t);
                }
            }
        }
        for v in t.0.values_mut() {
            v.sort_unstable();
            v.dedup()
        }
        t
    }
    pub fn apply(&self, f: &mut Frame, rank: u32) {
        let mut rows = vec![Vec::new(); 1024];
        for mask in 0..256u16 {
            if mask.count_ones() > 5 {
                continue;
            }
            let (ord, _, n) = sorted(&f.base, mask);
            let Some(blocks) = self.0.get(&encode(&f.base, &ord[..n])) else {
                continue;
            };
            for p in &mut rows[..1 << (2 * n)] {
                p.clear()
            }
            for (i, r) in f.rows.iter().enumerate() {
                let mut p = 0;
                for k in 0..n {
                    p |= ((r[ord[k] as usize] - 1) as usize) << (2 * k)
                }
                rows[p].push(i);
            }
            for &(a, b, h) in blocks {
                for &p in &rows[a] {
                    for &q in &rows[b] {
                        let slot = &mut f.links[edge_key(p, q, h)];
                        if *slot == LIVE {
                            *slot = rank
                        }
                    }
                }
            }
        }
    }
}
pub struct Local {
    pub size: usize,
    pub active: Set,
    pub masks: Vec<Vec<u8>>,
    hits: Vec<[Set; 5]>,
    changed: Set,
}
impl Local {
    pub fn new(f: &Frame) -> Self {
        let n = f.rows.len();
        let mut masks = vec![vec![0; n]; n];
        let mut hits = vec![[Set::EMPTY; 5]; n];
        let mut active = Set::EMPTY;
        for p in 0..n {
            if f.unary[p] != LIVE {
                continue;
            }
            active.insert(p);
            for q in 0..n {
                for h in 1..=4 {
                    if f.edge(p, q, h) == LIVE {
                        masks[p][q] |= 1 << h;
                        hits[p][h as usize].insert(q)
                    }
                }
            }
        }
        Self {
            size: n,
            active,
            masks,
            hits,
            changed: active,
        }
    }
    pub fn remove(&mut self, f: &mut Frame, p: usize, q: usize, h: u8, rank: u32) {
        let slot = &mut f.links[edge_key(p, q, h)];
        if *slot != LIVE {
            return;
        }
        *slot = rank;
        let k = REV[h as usize];
        self.masks[p][q] &= !(1 << h);
        self.masks[q][p] &= !(1 << k);
        self.hits[p][h as usize].remove(q);
        self.hits[q][k as usize].remove(p);
        self.changed.insert(p);
        self.changed.insert(q);
    }
    // Removing an edge changes only the support lists at its two
    // endpoints. Other pairs may be skipped in the next local pass.
    pub fn prune(&mut self, f: &mut Frame, mut rank: u32) {
        while !self.changed.none() {
            let dirty = self.changed;
            self.changed = Set::EMPTY;
            for p in 0..self.size {
                if !self.active.has(p) {
                    continue;
                }
                if f.around[p]
                    .iter()
                    .any(|d| !self.hits[p][d.b as usize].intersects(&f.cols[d.i][d.a as usize]))
                {
                    rank += 1;
                    f.unary[p] = rank;
                    self.active.remove(p);
                    for q in 0..self.size {
                        for h in Bits(self.masks[p][q] as u16) {
                            self.remove(f, p, q, h as u8, rank)
                        }
                    }
                }
            }
            if f.asks.iter().any(|(_, s)| !s.intersects(&self.active)) {
                f.root = rank + 1;
                break;
            }
            for p in 0..self.size {
                if !self.active.has(p) {
                    continue;
                }
                for q in 0..=p {
                    if !dirty.has(p) && !dirty.has(q) {
                        continue;
                    }
                    for h in Bits(self.masks[p][q] as u16) {
                        if p == q && h == 4 {
                            continue;
                        }
                        if f.uncovered(p, q, h as u8, &self.hits[p], &self.hits[q], |_| true) {
                            rank += 1;
                            self.remove(f, p, q, h as u8, rank);
                        }
                    }
                }
            }
        }
    }
    pub fn mass(&self) -> usize {
        self.masks
            .iter()
            .enumerate()
            .map(|(i, r)| {
                r[..=i]
                    .iter()
                    .map(|v| v.count_ones() as usize)
                    .sum::<usize>()
            })
            .sum()
    }
}
