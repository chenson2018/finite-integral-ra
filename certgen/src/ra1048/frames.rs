//! Anchors extend the oriented square C by a common source x, a common
//! source or sink y with x→y, and witnesses to two of three demands on xy.
use super::ordinary::*;
pub const LIVE: u32 = i32::MAX as u32;
// Local removals receive consecutive times within a round. At most
// 2*n*(n+1) + n + 1 positions can die in a single frame (n ≤ 1536).
// A multiple of STEP marks a simultaneous transfer between frames.
pub const STEP: u32 = 1 << 24;
pub const ABSENT: u16 = u16::MAX;
const W: usize = 24;
#[derive(Clone, Copy)]
pub struct Bits(pub u16);
impl Iterator for Bits {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 {
            return None;
        }
        let n = self.0.trailing_zeros() as usize;
        self.0 &= self.0 - 1;
        Some(n)
    }
}
#[derive(Clone, Copy)]
pub struct Set([u64; W]);
impl Set {
    pub const EMPTY: Self = Self([0; W]);
    pub fn insert(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64)
    }
    pub fn remove(&mut self, i: usize) {
        self.0[i / 64] &= !(1 << (i % 64))
    }
    pub fn has(&self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 != 0
    }
    pub fn intersects(&self, t: &Set) -> bool {
        (0..W).any(|i| self.0[i] & t.0[i] != 0)
    }
    pub fn none(&self) -> bool {
        self.0.iter().all(|&v| v == 0)
    }
    pub fn union(&mut self, t: &Set) {
        for i in 0..W {
            self.0[i] |= t.0[i]
        }
    }
    pub fn both(&self, t: &Set) -> Self {
        Self(std::array::from_fn(|i| self.0[i] & t.0[i]))
    }
}
pub fn key(r: &Map, n: usize) -> usize {
    let mut k = 0;
    for i in 0..n {
        k |= ((r[i] - 1) as usize) << (2 * i)
    }
    k
}
// Triangle storage. Order the two external vertices by profile
// number and use the converse label when swapping them.
pub fn edge_key(mut p: usize, mut q: usize, mut h: u8) -> usize {
    if p < q {
        std::mem::swap(&mut p, &mut q);
        h = REV[h as usize]
    }
    if p == q && h == 4 {
        h = 3
    }
    2 * p * (p + 1) + 4 * q + (h - 1) as usize
}
pub fn role(i: usize, x: usize, y: usize, z: u8) -> Demand {
    let (a, b) = match i {
        0 => (2, 3),
        1 => (3, 2),
        2 => (3, z),
        _ => unreachable!(),
    };
    Demand { i: x, j: y, a, b }
}
pub const CHOICES: [(usize, usize); 3] = [(0, 1), (0, 2), (1, 2)];
pub fn anchors() -> Vec<Board> {
    let mut bases = Vec::new();
    for z in [4, 3] {
        let mut c = Board::new(6);
        for i in 0..4 {
            c.link(i, (i + 1) % 4, 3);
            c.link(i, (i + 2) % 4, 2);
            c.link(i, 4, 4);
            c.link(i, 5, z);
        }
        c.link(4, 5, 3);
        for (a, b) in CHOICES {
            for r in c.rows(Some(role(a, 4, 5, z))) {
                let mut g = c;
                g.append(&r);
                for t in g.rows(Some(role(b, 4, 5, z))) {
                    let mut h = g;
                    h.append(&t);
                    bases.push(h);
                }
            }
        }
    }
    bases
}
// Each embedding uses its least numbered cycle vertex first.
pub fn cycles(g: &Board, mut f: impl FnMut(Map) -> bool) -> bool {
    let mut o = [0u16; N];
    let mut b = [0u16; N];
    let mut pred = [0u16; N];
    for i in 0..g.n {
        for j in 0..g.n {
            match g.labels[i][j] {
                2 => b[i] |= 1 << j,
                3 => o[i] |= 1 << j,
                4 => pred[i] |= 1 << j,
                _ => {}
            }
        }
    }
    for i in 0..g.n - 3 {
        let later = u16::MAX << (i + 1);
        for j in Bits(o[i] & later) {
            let pred2 = pred[i] & pred[j];
            if pred2 == 0 {
                continue;
            }
            for k in Bits(o[j] & b[i] & later) {
                let pred3 = pred2 & pred[k];
                if pred3 == 0 {
                    continue;
                }
                for t in Bits(o[k] & b[j] & pred[i] & later) {
                    let sources = pred3 & pred[t];
                    if sources == 0 {
                        continue;
                    }
                    let sinks = o[i] & o[j] & o[k] & o[t];
                    for x in Bits(sources) {
                        for y in Bits(o[x] & (sources | sinks)) {
                            let mut ord = [0; N];
                            let mut rem = (1u16 << g.n) - 1;
                            for (n, u) in [i, j, k, t, x, y].into_iter().enumerate() {
                                ord[n] = u as u8;
                                rem ^= 1 << u
                            }
                            for (n, u) in Bits(rem).enumerate() {
                                ord[n + 6] = u as u8
                            }
                            if f(ord) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    false
}
pub struct Frame {
    pub base: Board,
    pub rows: Vec<Map>,
    pub ids: Vec<u16>,
    pub root: u32,
    pub unary: Vec<u32>,
    pub links: Vec<u32>,
    pub asks: Vec<(Demand, Set)>,
    pub around: Vec<Vec<Demand>>,
    pub cols: [[Set; 5]; 8],
}
impl Frame {
    pub fn new(base: Board) -> Self {
        let rows = base.rows(None);
        let n = rows.len();
        assert!(n <= 64 * W);
        let mut ids = vec![ABSENT; 65536];
        let mut cols = [[Set::EMPTY; 5]; 8];
        let mut around = vec![];
        for (p, r) in rows.iter().enumerate() {
            ids[key(r, 8)] = p as u16;
            for k in 0..8 {
                cols[k][r[k] as usize].insert(p)
            }
            let mut b = base;
            b.append(r);
            around.push(b.asks().into_iter().filter(|d| d.j == 8).collect());
        }
        let asks = base
            .asks()
            .into_iter()
            .map(|d| {
                let set = cols[d.i][d.a as usize].both(&cols[d.j][d.b as usize]);
                (d, set)
            })
            .collect();
        let mut links = vec![0; 2 * n * (n + 1)];
        for p in 0..n {
            for q in 0..=p {
                let mut mask = 30;
                for k in 0..8 {
                    mask &= TABLE[REV[rows[p][k] as usize] as usize][rows[q][k] as usize];
                }
                for h in Bits(mask as u16) {
                    links[edge_key(p, q, h as u8)] = LIVE
                }
            }
        }
        Self {
            base,
            rows,
            ids,
            root: LIVE,
            unary: vec![LIVE; n],
            links,
            asks,
            around,
            cols,
        }
    }
    pub fn projected(&self, g: &Board, ord: &Map, x: usize) -> usize {
        let mut k = 0;
        for i in 0..8 {
            k |= ((g.labels[ord[i] as usize][x] - 1) as usize) << (2 * i)
        }
        let p = self.ids[k];
        assert_ne!(p, ABSENT);
        p as usize
    }
    pub fn pair(&self, p: usize, q: usize, h: u8) -> Board {
        let mut g = self.base;
        g.append(&self.rows[p]);
        let mut row = self.rows[q];
        row[8] = h;
        g.append(&row);
        g
    }
    pub fn edge(&self, p: usize, q: usize, h: u8) -> u32 {
        self.links[edge_key(p, q, h)]
    }
    pub fn add_meet(
        &self,
        p: usize,
        q: usize,
        h: u8,
        s: &[Set; 5],
        t: &[Set; 5],
        w: &Set,
        mut bad: impl FnMut(Demand) -> bool,
    ) -> bool {
        let (x, y) = (&self.rows[p], &self.rows[q]);
        for &d in &self.around[p] {
            if (y[d.i] != d.a || h != d.b)
                && !s[d.b as usize].intersects(&self.cols[d.i][d.a as usize])
                && bad(d)
            {
                return true;
            }
        }
        for &d in &self.around[q] {
            if (x[d.i] != d.a || REV[h as usize] != d.b)
                && !t[d.b as usize].intersects(&self.cols[d.i][d.a as usize])
                && bad(Demand { j: 9, ..d })
            {
                return true;
            }
        }
        for (d, set) in &self.asks {
            if !set.has(p) && !set.has(q) && !w.intersects(set) && bad(*d) {
                return true;
            }
        }
        false
    }
    // Check all demands with two external vertices p and q. For
    // witness profiles that work with both vertices, s[a] keeps those
    // admitting label a from p, t[b] those admitting b from q. Their
    // union w is enough for the demands between anchors.
    pub fn uncovered(
        &self,
        p: usize,
        q: usize,
        h: u8,
        r: &[Set; 5],
        u: &[Set; 5],
        mut bad: impl FnMut(Demand) -> bool,
    ) -> bool {
        let mut s = [Set::EMPTY; 5];
        let mut t = s;
        let mut w = Set::EMPTY;
        for a in 1..5 {
            for b in 1..5 {
                if !ok(h, a, b) {
                    continue;
                }
                let both = r[a as usize].both(&u[b as usize]);
                if both.none()
                    && !(0..8).any(|k| {
                        self.rows[p][k] == REV[a as usize] && self.rows[q][k] == REV[b as usize]
                    })
                    && bad(Demand { i: 8, j: 9, a, b })
                {
                    return true;
                }
                s[a as usize].union(&both);
                t[b as usize].union(&both);
                w.union(&both);
            }
        }
        self.add_meet(p, q, h, &s, &t, &w, bad)
    }
}
