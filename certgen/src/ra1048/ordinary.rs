//! Recover a game proof from eliminated finite boards.
//! The search supplies only a list of impossible boards in dependency order.
//! Try low-branching challenges first, identifying an earlier obstruction
//! in each reply up to a permutation of the vertices.
use std::collections::HashMap;
use std::fmt::Write;

pub const N: usize = 12;
pub type Map = [u8; N];
#[derive(Debug, Clone, Copy)]
pub struct Board {
    pub n: usize,
    pub labels: [Map; N],
}
pub const REV: [u8; 5] = [0, 1, 2, 4, 3];
// The bit indexed by c of TABLE[a][b] tests a ; b ≥ c.
pub const TABLE: [[u8; 5]; 5] = [
    [1, 2, 4, 8, 16],
    [2, 31, 30, 30, 14],
    [4, 30, 7, 26, 26],
    [8, 22, 26, 14, 31],
    [16, 30, 26, 29, 22],
];
pub fn ok(h: u8, a: u8, b: u8) -> bool {
    TABLE[h as usize][b as usize] & (1 << a) != 0
}
#[derive(Clone, Copy, Debug)]
pub struct Demand {
    pub i: usize,
    pub j: usize,
    pub a: u8,
    pub b: u8,
}
impl Demand {
    pub fn fits(self, row: &Map) -> bool {
        row[self.i] == self.a && row[self.j] == self.b
    }
    pub fn paid(self, g: &Board) -> bool {
        (0..g.n).any(|k| g.labels[self.i][k] == self.a && g.labels[self.j][k] == self.b)
    }
}
impl Board {
    pub fn new(n: usize) -> Self {
        Self {
            n,
            labels: [[0; N]; N],
        }
    }
    pub fn link(&mut self, i: usize, j: usize, h: u8) {
        self.labels[i][j] = h;
        self.labels[j][i] = REV[h as usize];
    }
    pub fn decode(n: usize, mut c: u64) -> Self {
        let mut b = Self::new(n);
        for j in (1..n).rev() {
            for i in (0..j).rev() {
                b.link(i, j, 1 + (c & 3) as u8);
                c >>= 2
            }
        }
        assert_eq!(c, 0);
        b
    }
    pub fn code(&self) -> String {
        let mut s = String::new();
        for j in 1..self.n {
            for i in 0..j {
                s.push((48 + self.labels[i][j]) as char)
            }
        }
        s
    }
    pub fn append(&mut self, r: &Map) {
        for i in 0..self.n {
            self.link(i, self.n, r[i])
        }
        self.n += 1;
    }
    pub fn rows(&self, req: Option<Demand>) -> Vec<Map> {
        fn enumerate(g: &Board, r: &mut Map, k: usize, out: &mut Vec<Map>) {
            if k == g.n {
                out.push(*r);
                return;
            }
            let fixed = r[k];
            let mut mask = if fixed == 0 { 30 } else { 1u8 << fixed };
            for j in 0..k {
                mask &= TABLE[g.labels[k][j] as usize][r[j] as usize];
            }
            while mask != 0 {
                r[k] = mask.trailing_zeros() as u8;
                enumerate(g, r, k + 1, out);
                mask &= mask - 1;
            }
            r[k] = fixed;
        }
        let mut r = [0; N];
        if let Some(d) = req {
            r[d.i] = d.a;
            r[d.j] = d.b
        }
        let mut out = Vec::new();
        enumerate(self, &mut r, 0, &mut out);
        out
    }
    pub fn asks(&self) -> Vec<Demand> {
        let mut out = vec![];
        for j in 1..self.n {
            for i in 0..j {
                let h = self.labels[i][j];
                for a in 1..5 {
                    for b in 1..5 {
                        let d = Demand { i, j, a, b };
                        if ok(h, a, b) && !d.paid(self) {
                            out.push(d)
                        }
                    }
                }
            }
        }
        out
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Ref {
    pub id: usize,
    pub n: usize,
    pub map: Map,
}
pub fn emit(id: usize, g: &Board, d: Option<Demand>, links: &[Ref]) -> String {
    let mut s = format!("{id} {} {} ", g.n, g.code());
    if let Some(d) = d {
        for x in [d.i, d.j, d.a as usize, d.b as usize] {
            s.push((48 + x as u8) as char)
        }
    } else {
        s.push('-')
    }
    for r in links {
        write!(s, " {}+", r.id).unwrap();
        for x in &r.map[..r.n] {
            s.push((97 + x) as char)
        }
    }
    s
}

// The degrees of the four labels sort a small board most of the way.
// Insert all permutations of equal-degree vertices into the dictionary,
// so that each query needs just one sort and one lookup.
pub fn sorted(g: &Board, mut set: u16) -> (Map, [u32; N], usize) {
    let mut perm = [0; N];
    let mut degree = [0; N];
    let mut n = 0;
    while set != 0 {
        let i = set.trailing_zeros() as usize;
        for &j in &perm[..n] {
            let h = g.labels[i][j as usize];
            degree[i] += 1 << (h * 4);
            degree[j as usize] += 1 << (REV[h as usize] * 4);
        }
        perm[n] = i as u8;
        n += 1;
        set &= set - 1;
    }
    perm[..n].sort_unstable_by_key(|&i| (degree[i as usize], i));
    (perm, degree, n)
}
pub fn encode(g: &Board, p: &[u8]) -> u64 {
    let mut key = 1;
    for j in 1..p.len() {
        for i in 0..j {
            key = (key << 2) | (g.labels[p[i] as usize][p[j] as usize] - 1) as u64;
        }
    }
    key
}
#[derive(Clone, Copy)]
struct Node {
    g: Board,
    saved: Option<usize>,
}
pub struct Library {
    index: HashMap<u64, (usize, Map)>,
    nodes: Vec<Node>,
    least: usize,
}
impl Library {
    pub fn new() -> Self {
        Self {
            index: HashMap::new(),
            nodes: Vec::new(),
            least: 8,
        }
    }
    pub fn len(&self) -> usize {
        self.nodes.len()
    }
    pub fn saved(&self, id: usize) -> Option<usize> {
        self.nodes[id].saved
    }
    pub fn mark(&mut self, id: usize, saved: usize) {
        self.nodes[id].saved = Some(saved);
    }
    pub fn board(&self, id: usize) -> Board {
        self.nodes[id].g
    }
    pub fn add(&mut self, g: Board) -> usize {
        assert!(g.n <= 7);
        self.least = self.least.min(g.n);
        let (mut p, d, n) = sorted(&g, (1 << g.n) - 1);
        if let Some(&(id, _)) = self.index.get(&encode(&g, &p[..n])) {
            return id;
        }
        let id = self.nodes.len();
        fn insert(
            g: &Board,
            id: usize,
            idx: &mut HashMap<u64, (usize, Map)>,
            d: &[u32; N],
            p: &mut Map,
            k: usize,
        ) {
            if k == g.n {
                idx.insert(encode(g, &p[..k]), (id, *p));
                return;
            }
            for i in k..g.n {
                if d[p[k] as usize] != d[p[i] as usize] {
                    break;
                }
                p.swap(k, i);
                insert(g, id, idx, d, p, k + 1);
                p.swap(k, i);
            }
        }
        insert(&g, id, &mut self.index, &d, &mut p, 0);
        self.nodes.push(Node { g, saved: None });
        id
    }
    fn cost(&self, id: usize) -> usize {
        let node = self.nodes[id];
        if node.saved.is_some() {
            0
        } else {
            node.g.n
        }
    }
    pub fn subboard(&self, g: &Board, set: u16, bound: usize) -> Option<Ref> {
        let (p, _, n) = sorted(g, set);
        let (id, q) = *self.index.get(&encode(g, &p[..n]))?;
        if id >= bound {
            return None;
        }
        let mut map = [0; N];
        for i in 0..n {
            map[q[i] as usize] = p[i]
        }
        Some(Ref { id, n, map })
    }
    // Search subsets containing every required vertex in increasing
    // size. The last two lines of the inner loop advance the k-bit
    // combination over the remaining vertices (Gosper’s hack).
    pub fn hit(&self, g: &Board, bound: usize, required: u16) -> Option<Ref> {
        let full = (1 << g.n) - 1;
        let mut best = None;
        let mut price = (usize::MAX, usize::MAX);
        let req = required.count_ones() as usize;
        for n in self.least.max(req)..=g.n.min(7) {
            let k = n - req;
            let mut s = (1u16 << k) - 1;
            while s < (1 << (g.n - req)) {
                let mut chosen = required;
                let mut free = full ^ required;
                let mut l = s;
                while l != 0 {
                    if l & 1 != 0 {
                        chosen |= free & free.wrapping_neg()
                    }
                    free &= free - 1;
                    l >>= 1;
                }
                if let Some(r) = self.subboard(g, chosen, bound) {
                    let score = (self.cost(r.id), r.id);
                    if score < price {
                        price = score;
                        best = Some(r);
                        if score.0 == 0 {
                            return best;
                        }
                    }
                }
                if k == 0 {
                    break;
                }
                let y = s + (s & s.wrapping_neg());
                s = y | (((s ^ y) >> 2) >> s.trailing_zeros());
            }
            if best.is_some() {
                return best;
            }
        }
        best
    }
    pub fn plan(&self, id: usize) -> (Demand, Vec<Ref>) {
        let mut g = self.nodes[id].g;
        let rows = g.rows(None);
        let mut cache = vec![None; rows.len()];
        let mut options = g
            .asks()
            .into_iter()
            .map(|d| (rows.iter().filter(|r| d.fits(*r)).count(), d))
            .collect::<Vec<_>>();
        options.sort_by_key(|&(k, _)| k);
        let mut best = None;
        let mut cost = usize::MAX;
        'ask: for (count, d) in options {
            let mut here = 2 * count;
            if here >= cost {
                break;
            }
            let mut refs = vec![];
            for (i, r) in rows.iter().enumerate() {
                if !d.fits(r) {
                    continue;
                }
                let hit = cache[i].get_or_insert_with(|| {
                    g.append(r);
                    let found = self.hit(&g, id, 1 << (g.n - 1));
                    g.n -= 1;
                    found
                });
                let Some(q) = *hit else { continue 'ask };
                here += self.cost(q.id);
                if here >= cost {
                    continue 'ask;
                }
                refs.push(q);
            }
            cost = here;
            best = Some((d, refs));
        }
        best.unwrap_or_else(|| panic!("cannot derive line {id} {}", g.code()))
    }
}
