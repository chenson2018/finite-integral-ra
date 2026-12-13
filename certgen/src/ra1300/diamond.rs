//! The 311111 game, using 311113 as the previously established first line.
//!
//! Fix four vertices of the diamond, then two witnesses touching its ends by
//! a and b. There are nine frames up to swapping the middle two vertices
//! and reversing all arrows. Each frame has a designated challenge, as
//! does each surviving seven-vertex board. The choices below only direct
//! the search. Every reply is accounted for in the generated proof.
//!
//! For each anchor of seven or eight vertices, a profile records all
//! labels from the anchor to a single new point. Maintain a table of
//! possible labels between two such points. A local round discards
//! entries which fail a challenge. A transfer round checks the surviving
//! entries against all the other anchors embedded in the same board.
//! Store deletion times so the proof can be reconstructed in dependency
//! order, omitting entries that were never used.

use std::collections::HashMap;
use std::fmt::Write;

const SIX: &[(&str, &str)] = &[
    ("311111123321332", "2313"),
    ("311111123321342", "4541"),
    ("311111123321442", "4513"),
    ("311111123321443", "0434"),
    ("311111123421332", "4514"),
    ("311111123421342", "2314"),
    ("311111123421432", "0433"),
    ("311111124421332", "4514"),
    ("311111124421334", "0433"),
];
const SEVEN: &[(&str, &str)] = &[
    ("311111123321332131312", "2331"),
    ("311111123321332141312", "2331"),
    ("311111123321332311321", "2331"),
    ("311111123321332411321", "2331"),
    ("311111123321332431322", "2634"),
    ("311111123321342232241", "0614"),
    ("311111123321342242241", "2331"),
    ("311111123321342311141", "4611"),
    ("311111123321342411141", "4611"),
    ("311111123321442131113", "5611"),
    ("311111123321442141113", "5611"),
    ("311111123321442322213", "5611"),
    ("311111123321442422213", "1613"),
    ("311111123321442432213", "1611"),
    ("311111123321443311143", "4611"),
    ("311111123321443322242", "4541"),
    ("311111123321443322243", "0611"),
    ("311111123421332131114", "5611"),
    ("311111123421332141114", "5611"),
    ("311111123421332322214", "1614"),
    ("311111123421332422214", "2331"),
    ("311111123421342131412", "0614"),
    ("311111123421342141412", "2331"),
    ("311111123421342311421", "1614"),
    ("311111123421342411421", "2331"),
    ("311111123421342431422", "2633"),
    ("311111123421432311133", "4611"),
    ("311111123421432311134", "4611"),
    ("311111123421432322232", "1614"),
    ("311111123421432322233", "0611"),
    ("311111123421432322234", "0611"),
    ("311111123421432324232", "1614"),
    ("311111124421332131114", "5611"),
    ("311111124421332141114", "5611"),
    ("311111124421332322214", "1614"),
    ("311111124421332422214", "2314"),
    ("311111124421332432214", "1611"),
    ("311111124421334311131", "4611"),
    ("311111124421334311134", "4611"),
    ("311111124421334322232", "1614"),
    ("311111124421334322234", "0611"),
];

const ALIVE: u32 = u32::MAX;
const STRIDE: u32 = 1 << 25;
const NONE: usize = u16::MAX as usize;
type Row = [u8; 12];

fn rev(c: u8) -> u8 {
    if c > 2 {
        7 - c
    } else {
        c
    }
}
fn flip(c: u8, reverse: bool) -> u8 {
    if reverse {
        rev(c)
    } else {
        c
    }
}

// h = ij, a = iw, b = jw.
fn ok(h: u8, a: u8, b: u8) -> bool {
    !(h + a + b == 4 && h * a * b == 2) && (h < 3 || a < 3 || b < 3 || (h == b && a != b))
}
fn bit(h: u8) -> u8 {
    1 << (h - 1)
}
fn take(m: &mut u8) -> u8 {
    let k = m.trailing_zeros();
    *m &= *m - 1;
    k as u8 + 1
}
fn code(p: &Row, n: usize) -> usize {
    p[..n]
        .iter()
        .enumerate()
        .map(|(i, &c)| ((c - 1) as usize) << (2 * i))
        .sum()
}
#[derive(Clone, Copy, Default)]
struct Demand {
    i: usize,
    j: usize,
    a: u8,
    b: u8,
}
impl Demand {
    fn parse(s: &str) -> Self {
        let t = s.as_bytes();
        Self {
            i: (t[0] - 48) as usize,
            j: (t[1] - 48) as usize,
            a: t[2] - 48,
            b: t[3] - 48,
        }
    }
    fn matches(self, p: &Row) -> bool {
        p[self.i] == self.a && p[self.j] == self.b
    }
    fn fits(self, word: usize) -> bool {
        1 + ((word >> (2 * self.i)) & 3) == self.a as usize
            && 1 + ((word >> (2 * self.j)) & 3) == self.b as usize
    }
    fn paid(self, b: &Board) -> bool {
        (0..b.n).any(|k| b.t[self.i][k] == self.a && b.t[self.j][k] == self.b)
    }
    fn map(self, ord: &Row, r: bool) -> Self {
        Self {
            i: ord[self.i] as usize,
            j: ord[self.j] as usize,
            a: flip(self.a, r),
            b: flip(self.b, r),
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Board {
    n: usize,
    t: [Row; 12],
}
impl Board {
    fn link(&mut self, i: usize, j: usize, c: u8) {
        self.t[i][j] = c;
        self.t[j][i] = rev(c);
    }
    fn add(mut self, p: &Row) -> Self {
        for (i, &c) in p[..self.n].iter().enumerate() {
            self.link(i, self.n, c);
        }
        self.n += 1;
        self
    }
    fn parse(s: &str) -> Self {
        let mut b = Self::default();
        b.n = 1;
        let mut it = s.bytes();
        while it.len() != 0 {
            for i in 0..b.n {
                b.link(i, b.n, it.next().unwrap() - 48);
            }
            b.n += 1;
        }
        b
    }
    fn text(&self) -> String {
        let mut s = String::new();
        for j in 1..self.n {
            for i in 0..j {
                s.push((48 + self.t[i][j]) as char);
            }
        }
        s
    }
    fn rows(&self, d: Option<Demand>) -> Vec<Row> {
        fn extend(g: &Board, d: Option<Demand>, r: &mut Row, i: usize, v: &mut Vec<Row>) {
            if i == g.n {
                v.push(*r);
                return;
            }
            for c in 1..=4 {
                if let Some(d) = d {
                    if i == d.i && c != d.a || i == d.j && c != d.b {
                        continue;
                    }
                }
                if (0..i).all(|j| ok(g.t[j][i], r[j], c)) {
                    r[i] = c;
                    extend(g, d, r, i + 1, v);
                }
            }
        }
        let mut v = Vec::new();
        extend(self, d, &mut [0; 12], 0, &mut v);
        v
    }
    fn demands(&self) -> Vec<Demand> {
        let mut v = Vec::new();
        for i in 0..self.n {
            for j in i + 1..self.n {
                for a in 1..=4 {
                    for b in 1..=4 {
                        let d = Demand { i, j, a, b };
                        if ok(self.t[i][j], a, b) && !d.paid(self) {
                            v.push(d);
                        }
                    }
                }
            }
        }
        v
    }
}

struct Bits(u16);
impl Iterator for Bits {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 {
            return None;
        }
        let j = self.0.trailing_zeros();
        self.0 &= self.0 - 1;
        Some(j as usize)
    }
}

#[derive(Clone, Copy)]
struct Frame {
    state: usize,
    ord: Row,
    reverse: bool,
}
#[derive(Clone, Copy)]
struct View {
    state: usize,
    swap: bool,
    reverse: bool,
}
struct Game {
    states: Vec<State>,
    views: [Vec<View>; 128],
    first7: usize,
    first8: usize,
}
fn tag(x: u8, y: u8, p: u8, q: u8, h: u8) -> usize {
    ((((x - 3) * 8 + (y - 3) * 4 + (p - 3) * 2 + (q - 3)) * 5) + h) as usize
}
#[derive(Default)]
struct Neighbors {
    a: [u16; 12],
    b: [u16; 12],
    out: [u16; 12],
}
impl Neighbors {
    fn of(g: &Board) -> Self {
        let mut s = Self::default();
        for i in 0..g.n {
            for j in 0..g.n {
                match g.t[i][j] {
                    1 => s.a[i] |= 1 << j,
                    2 => s.b[i] |= 1 << j,
                    3 => s.out[i] |= 1 << j,
                    _ => {}
                }
            }
        }
        s
    }
    fn crossing(&self, n: usize) -> Option<Row> {
        for u in 0..n {
            for v in Bits(self.out[u]) {
                let common = self.a[u] & self.a[v];
                for c in Bits(common) {
                    if let Some(d) = Bits(common & self.out[c]).next() {
                        let mut r = [0; 12];
                        r[..4].copy_from_slice(&[u as u8, v as u8, c as u8, d as u8]);
                        return Some(r);
                    }
                }
            }
        }
        None
    }
    fn frames(&self, game: &Game, g: &Board, mut f: impl FnMut(Frame) -> bool) -> bool {
        for u in 0..g.n {
            for v in Bits(self.out[u]) {
                let common = self.a[u] & self.a[v];
                if common.count_ones() < 2 {
                    continue;
                }
                let xs = self.a[u] & self.b[v];
                let ys = self.b[u] & self.a[v];
                if xs == 0 || ys == 0 {
                    continue;
                }
                let mut cs = Bits(common);
                while let Some(c) = cs.next() {
                    for d in Bits(cs.0 & self.a[c]) {
                        for x in Bits(xs) {
                            for y in Bits(ys) {
                                let t = tag(g.t[c][x], g.t[d][x], g.t[c][y], g.t[d][y], g.t[x][y]);
                                let used =
                                    (1 << u) | (1 << v) | (1 << c) | (1 << d) | (1 << x) | (1 << y);
                                let mut ord = [0; 12];
                                for (i, j) in Bits(((1 << g.n) - 1) ^ used).enumerate() {
                                    ord[6 + i] = j as u8;
                                }
                                for &View {
                                    state,
                                    swap,
                                    reverse,
                                } in &game.views[t]
                                {
                                    ord[..6].copy_from_slice(&[
                                        u as u8, v as u8, c as u8, d as u8, x as u8, y as u8,
                                    ]);
                                    if reverse {
                                        ord.swap(0, 1);
                                        ord.swap(4, 5);
                                    }
                                    if swap {
                                        ord.swap(2, 3);
                                    }
                                    if f(Frame {
                                        state,
                                        ord,
                                        reverse,
                                    }) {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        false
    }
}

fn locate(mut p: usize, mut q: usize, mut h: u8) -> usize {
    if p < q {
        std::mem::swap(&mut p, &mut q);
        h = rev(h);
    }
    if p == q && h == 4 {
        h = 3;
    }
    2 * p * (p + 1) + 4 * q + h as usize - 1
}

struct State {
    base: Board,
    next: Option<Demand>,
    child: Vec<u16>,
    rows: Vec<Row>,
    ids: Vec<u16>,
    lost: u32,
    dead: Vec<u32>,
    links: Vec<u32>,
}
impl State {
    fn new(base: Board, next: Option<Demand>, rows: Vec<Row>) -> Self {
        let n = rows.len();
        let mut ids = vec![u16::MAX; 1 << (2 * base.n)];
        for (i, p) in rows.iter().enumerate() {
            ids[code(p, base.n)] = i as u16;
        }
        Self {
            base,
            next,
            child: if next.is_some() {
                vec![u16::MAX; ids.len()]
            } else {
                Vec::new()
            },
            rows,
            ids,
            lost: ALIVE,
            dead: vec![ALIVE; n],
            links: vec![0; 2 * n * (n + 1)],
        }
    }
    fn edge(&self, p: usize, q: usize, h: u8) -> u32 {
        self.links[locate(p, q, h)]
    }
    fn pair(&self, p: usize, q: usize, h: u8) -> Board {
        let mut r = self.rows[q];
        r[self.base.n] = h;
        self.base.add(&self.rows[p]).add(&r)
    }
    fn init_links(&mut self, parent: Option<(&State, &[usize])>) {
        let n = self.base.n;
        for p in 0..self.rows.len() {
            for q in 0..=p {
                for h in 1..=4 {
                    let (a, b) = (&self.rows[p], &self.rows[q]);
                    if let Some((s, idx)) = parent {
                        if s.edge(idx[p], idx[q], h) != ALIVE || !ok(h, rev(a[7]), rev(b[7])) {
                            continue;
                        }
                        // Any new square must involve both profiles, pivot 7, and an anchor vertex.
                        if (0..7).any(|i| {
                            let r = self.base.t[i][7];
                            (a[7] == 1 && b[7] == 1 && a[i] == 1 && b[i] == 1 && r >= 3 && h >= 3)
                                || (a[7] == 1
                                    && b[7] >= 3
                                    && a[i] >= 3
                                    && b[i] == 1
                                    && r == 1
                                    && h == 1)
                                || (a[7] >= 3
                                    && b[7] == 1
                                    && a[i] == 1
                                    && b[i] >= 3
                                    && r == 1
                                    && h == 1)
                        }) {
                            continue;
                        }
                    } else {
                        if !(0..n).all(|i| ok(h, rev(a[i]), rev(b[i]))) {
                            continue;
                        }
                        let g = self.pair(p, q, h);
                        if Neighbors::of(&g).crossing(g.n).is_some() {
                            continue;
                        }
                    }
                    self.links[locate(p, q, h)] = ALIVE;
                }
            }
        }
    }
}

// Bitsets are indexed by live profile number within a round. Word count
// depends on the number of profiles at the beginning of the round.
#[derive(Clone, Copy)]
struct Set<const W: usize>([u64; W]);
impl<const W: usize> Set<W> {
    const EMPTY: Self = Self([0; W]);
    fn insert(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64);
    }
    fn remove(&mut self, i: usize) {
        self.0[i / 64] &= !(1 << (i % 64));
    }
    fn has(&self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 != 0
    }
    fn union(&mut self, t: &Self) {
        for i in 0..W {
            self.0[i] |= t.0[i];
        }
    }
    fn inter(mut self, t: &Self) -> Self {
        for i in 0..W {
            self.0[i] &= t.0[i];
        }
        self
    }
    fn diff(mut self, t: &Self) -> Self {
        for i in 0..W {
            self.0[i] &= !t.0[i];
        }
        self
    }
    fn is_empty(&self) -> bool {
        self.0.iter().all(|&x| x == 0)
    }
    fn intersects(&self, t: &Self) -> bool {
        (0..W).any(|i| self.0[i] & t.0[i] != 0)
    }
    fn subset(&self, t: &Self) -> bool {
        (0..W).all(|i| self.0[i] & !t.0[i] == 0)
    }
    fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(i, &w)| {
            let mut rest = w;
            std::iter::from_fn(move || {
                if rest == 0 {
                    return None;
                }
                let j = rest.trailing_zeros();
                rest &= rest - 1;
                Some(64 * i + j as usize)
            })
        })
    }
}

struct Local<const W: usize> {
    anchor: Vec<[Set<W>; 5]>,
    arrows: Vec<Set<W>>,
    old: Vec<Set<W>>,
    required: Vec<Vec<(usize, usize, usize)>>,
    hits: [Vec<(usize, usize)>; 5],
    rows: Vec<Row>,
    ids: Vec<usize>,
    live: Vec<bool>,
    mask: Vec<Vec<u8>>,
    links: Vec<[Set<W>; 5]>,
    touched: Vec<bool>,
    rank: u32,
}

impl<const W: usize> Local<W> {
    fn new(s: &State, phase: u32) -> Self {
        let n = s.base.n;
        let ids: Vec<_> = (0..s.rows.len()).filter(|&p| s.dead[p] == ALIVE).collect();
        let rows: Vec<_> = ids.iter().map(|&p| s.rows[p]).collect();
        let k = rows.len();
        assert!(k <= 64 * W);
        let mut anchor = vec![[Set::EMPTY; 5]; n];
        let mut arrows = vec![Set::EMPTY; n];
        let mut mask = vec![vec![0; k]; k];
        let mut links = vec![[Set::EMPTY; 5]; k];
        let mut required = vec![Vec::new(); k];
        let mut hits: [Vec<_>; 5] = Default::default();
        for h in 1..=4 {
            for a in 1..=4 {
                for b in 1..=4 {
                    if ok(h, a, b) {
                        hits[h as usize].push((a as usize, b as usize));
                    }
                }
            }
        }
        for (p, r) in rows.iter().enumerate() {
            for i in 0..n {
                anchor[i][r[i] as usize].insert(p);
                if r[i] >= 3 {
                    arrows[i].insert(p);
                }
                for &(a, b) in &hits[r[i] as usize] {
                    if !(0..n).any(|j| s.base.t[i][j] as usize == a && rev(r[j]) as usize == b) {
                        required[p].push((i, a, b));
                    }
                }
            }
            for q in 0..k {
                for h in 1..=4 {
                    if s.edge(ids[p], ids[q], h) == ALIVE {
                        mask[p][q] |= bit(h);
                        links[p][h as usize].insert(q);
                    }
                }
            }
        }
        let old = s
            .base
            .demands()
            .into_iter()
            .map(|d| anchor[d.i][d.a as usize].inter(&anchor[d.j][d.b as usize]))
            .collect();
        Self {
            anchor,
            arrows,
            old,
            required,
            hits,
            rows,
            ids,
            live: vec![true; k],
            mask,
            links,
            touched: vec![false; k],
            rank: phase * STRIDE + 1,
        }
    }
    fn remove(&mut self, s: &mut State, p: usize, q: usize, h: u8) {
        if self.live[p] && self.live[q] {
            self.rank += 1;
            s.links[locate(self.ids[p], self.ids[q], h)] = self.rank;
        }
        self.mask[p][q] &= !bit(h);
        self.mask[q][p] &= !bit(rev(h));
        self.links[p][h as usize].remove(q);
        self.links[q][rev(h) as usize].remove(p);
        self.touched[p] = true;
        self.touched[q] = true;
    }

    // Check one profile pair by intersecting sets of possible witnesses.
    fn valid(&self, p: usize, q: usize, h: u8) -> bool {
        let n = self.anchor.len();
        let mut u = [Set::EMPTY; 5];
        let mut v = [Set::EMPTY; 5];
        let mut any = Set::EMPTY;
        let mut no = [Set::EMPTY; 3];
        if h != 2 {
            for i in 0..n {
                let (a, b) = (self.rows[p][i], self.rows[q][i]);
                if h >= 3 && a == 1 && b == 1 {
                    no[0].union(&self.arrows[i]);
                }
                if h == 1 && a == 1 && b >= 3 {
                    no[1].union(&self.anchor[i][1]);
                }
                if h == 1 && a >= 3 && b == 1 {
                    no[2].union(&self.anchor[i][1]);
                }
            }
        }
        for &(a, b) in &self.hits[h as usize] {
            let mut t = self.links[p][a].inter(&self.links[q][b]);
            if h >= 3 && a == 1 && b == 1 {
                t = t.diff(&no[0]);
            }
            if h == 1 && a >= 3 && b == 1 {
                t = t.diff(&no[1]);
            }
            if h == 1 && a == 1 && b >= 3 {
                t = t.diff(&no[2]);
            }
            if t.is_empty()
                && !(0..n).any(|i| {
                    rev(self.rows[p][i]) as usize == a && rev(self.rows[q][i]) as usize == b
                })
            {
                return false;
            }
            u[a].union(&t);
            v[b].union(&t);
            any.union(&t);
        }
        for &(i, a, b) in &self.required[p] {
            if (self.rows[q][i] as usize != a || h as usize != b)
                && !u[b].intersects(&self.anchor[i][a])
            {
                return false;
            }
        }
        for &(i, a, b) in &self.required[q] {
            if (self.rows[p][i] as usize != a || rev(h) as usize != b)
                && !v[b].intersects(&self.anchor[i][a])
            {
                return false;
            }
        }
        self.old
            .iter()
            .all(|s| s.has(p) || s.has(q) || any.intersects(s))
    }

    // Dense rounds handle all q simultaneously, for fixed p and h.
    // A candidate witness t must be adjacent to both p and q, with no
    // crossing square involving p,q,t and any single anchor vertex.
    fn forbidden(&self, p: usize, t: usize, h: u8) -> [Set<W>; 3] {
        let mut no = [Set::EMPTY; 3];
        if h != 2 {
            for i in 0..self.anchor.len() {
                let (x, y) = (self.rows[p][i], self.rows[t][i]);
                if h >= 3 && x == 1 && y >= 3 {
                    no[0].union(&self.anchor[i][1]);
                }
                if h == 1 && x == 1 && y == 1 {
                    no[1].union(&self.arrows[i]);
                }
                if h == 1 && x >= 3 && y == 1 {
                    no[2].union(&self.anchor[i][1]);
                }
            }
        }
        no
    }
    fn possible(&self, t: usize, h: u8, a: usize, b: usize, no: &[Set<W>; 3]) -> Set<W> {
        let w = self.links[t][rev(b as u8) as usize];
        if h >= 3 && a == 1 && b == 1 {
            w.diff(&no[0])
        } else if h == 1 && a >= 3 && b == 1 {
            w.diff(&no[1])
        } else if h == 1 && a == 1 && b >= 3 {
            w.diff(&no[2])
        } else {
            w
        }
    }
    fn dense(&mut self, s: &mut State) {
        let k = self.rows.len();
        let mut any = vec![Set::EMPTY; k];
        let mut by_label = vec![[Set::EMPTY; 5]; k];
        for p in 0..k {
            if self.live[p] {
                for h in 1..=4 {
                    let mut qs = self.links[p][h as usize];
                    if qs.is_empty() {
                        continue;
                    }
                    for t in 0..k {
                        any[t] = Set::EMPTY;
                        let mut mask = self.mask[p][t];
                        if mask == 0 {
                            continue;
                        }
                        let no = self.forbidden(p, t, h);
                        while mask != 0 {
                            let a = take(&mut mask) as usize;
                            let mut v = Set::EMPTY;
                            for b in 1..=4 {
                                if ok(h, a as u8, b as u8) {
                                    v.union(&self.possible(t, h, a, b, &no));
                                }
                            }
                            by_label[t][a] = v;
                            any[t].union(&v);
                        }
                    }
                    for &(a, b) in &self.hits[h as usize] {
                        let mut v = Set::EMPTY;
                        for i in 0..self.anchor.len() {
                            if rev(self.rows[p][i]) as usize == a {
                                v.union(&self.anchor[i][rev(b as u8) as usize]);
                            }
                        }
                        if qs.subset(&v) {
                            continue;
                        }
                        for t in self.links[p][a].iter() {
                            let no = if (h >= 3 && a == 1 && b == 1)
                                || (h == 1 && ((a >= 3 && b == 1) || (a == 1 && b >= 3)))
                            {
                                self.forbidden(p, t, h)
                            } else {
                                [Set::EMPTY; 3]
                            };
                            v.union(&self.possible(t, h, a, b, &no));
                            if qs.subset(&v) {
                                break;
                            }
                        }
                        qs = qs.inter(&v);
                    }
                    for &(i, a, b) in &self.required[p] {
                        let mut v = if h as usize == b {
                            self.anchor[i][a]
                        } else {
                            Set::EMPTY
                        };
                        for t in self.anchor[i][a].inter(&self.links[p][b]).iter() {
                            v.union(&by_label[t][b]);
                            if qs.subset(&v) {
                                break;
                            }
                        }
                        qs = qs.inter(&v);
                    }
                    for set in &self.old {
                        if !set.has(p) {
                            let mut v = *set;
                            for t in set.iter() {
                                v.union(&any[t]);
                                if qs.subset(&v) {
                                    break;
                                }
                            }
                            qs = qs.inter(&v);
                        }
                    }
                    for q in self.links[p][h as usize].diff(&qs).iter() {
                        self.remove(s, p, q, h);
                    }
                }
            }
        }
    }
    fn run(mut self, s: &mut State) {
        let k = self.rows.len();
        let mut dirty = vec![true; k];
        loop {
            let before = self.rank;
            for p in 0..k {
                if self.live[p]
                    && self.required[p]
                        .iter()
                        .any(|&(i, a, b)| !self.anchor[i][a].intersects(&self.links[p][b]))
                {
                    self.rank += 1;
                    s.dead[self.ids[p]] = self.rank;
                    self.live[p] = false;
                    for t in &mut self.old {
                        t.remove(p);
                    }
                    for q in 0..k {
                        while self.mask[p][q] != 0 {
                            let h = self.mask[p][q].trailing_zeros() as u8 + 1;
                            self.remove(s, p, q, h);
                        }
                    }
                }
            }
            if self.old.iter().any(Set::is_empty) {
                s.lost = self.rank + 1;
                return;
            }
            if dirty.iter().filter(|&&x| x).count() * 5 > k {
                self.dense(s);
            } else {
                for p in 0..k {
                    if self.live[p] {
                        for q in 0..=p {
                            if self.live[q] && (dirty[p] || dirty[q]) {
                                for h in 1..=4 {
                                    if self.mask[p][q] & bit(h) != 0 && !self.valid(p, q, h) {
                                        self.remove(s, p, q, h);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if self.rank == before {
                return;
            }
            std::mem::swap(&mut dirty, &mut self.touched);
            self.touched.fill(false);
        }
    }
}

fn close(s: &mut State, phase: u32) {
    match s.dead.iter().filter(|&&r| r == ALIVE).count() {
        0..=512 => Local::<8>::new(s, phase).run(s),
        513..=768 => Local::<12>::new(s, phase).run(s),
        769..=1024 => Local::<16>::new(s, phase).run(s),
        _ => Local::<24>::new(s, phase).run(s),
    }
}

// Each bit represents one surviving anchor. For every two profiles over
// the shorter frame, record which anchors support these profiles joined
// by h. A profile may also denote one of the anchor vertices itself.
struct Projection {
    ids: Vec<u16>,
    width: usize,
    mask: Vec<u64>,
}
impl Projection {
    fn new(game: &Game, root: usize, depth: usize) -> Self {
        let s = &game.states[root];
        let n = s.base.n;
        let mut states = Vec::new();
        for &i in &s.child {
            if i != u16::MAX {
                let t = &game.states[i as usize];
                if t.lost == ALIVE {
                    if n + 1 == depth {
                        states.push(t);
                    } else {
                        for &j in &t.child {
                            if j != u16::MAX {
                                let u = &game.states[j as usize];
                                if u.lost == ALIVE {
                                    states.push(u);
                                }
                            }
                        }
                    }
                }
            }
        }
        assert!(states.len() <= 64);
        let mut v = Self {
            ids: vec![0; 1 << (2 * n)],
            width: 1,
            mask: Vec::new(),
        };
        for s in &states {
            for k in n..depth {
                v.index(project(&s.base, k, n));
            }
            for (i, r) in s.rows.iter().enumerate() {
                if s.dead[i] == ALIVE {
                    v.index(code(r, n));
                }
            }
        }
        v.mask.resize(4 * v.width * v.width, 0);
        for (i, s) in states.iter().enumerate() {
            let mark = 1u64 << i;
            let mut pivots = [0; 8];
            for j in n..depth {
                let a = v.ids[project(&s.base, j, n)] as usize;
                for k in n..j {
                    v.add(pivots[k], a, s.base.t[k][j], mark);
                }
                pivots[j] = a;
            }
            let mut active = Vec::new();
            for (p, r) in s.rows.iter().enumerate() {
                if s.dead[p] == ALIVE {
                    let a = v.ids[code(r, n)] as usize;
                    for k in n..depth {
                        v.add(pivots[k], a, r[k], mark);
                    }
                    active.push((p, a));
                }
            }
            for (j, &(p, a)) in active.iter().enumerate() {
                for &(q, b) in &active[..=j] {
                    for h in 1..=4 {
                        if s.edge(p, q, h) == ALIVE {
                            v.add(a, b, h, mark);
                        }
                    }
                }
            }
        }
        v
    }
    fn index(&mut self, p: usize) {
        if self.ids[p] == 0 {
            self.ids[p] = self.width as u16;
            self.width += 1;
        }
    }
    fn add(&mut self, p: usize, q: usize, h: u8, mark: u64) {
        self.mask[4 * (p * self.width + q) + h as usize - 1] |= mark;
        self.mask[4 * (q * self.width + p) + rev(h) as usize - 1] |= mark;
    }
    fn supports(&self, g: &Board, f: &Frame, words: &[usize; 12], n: usize) -> bool {
        let mut value = u64::MAX;
        for i in n..g.n {
            let p = self.ids[words[i]] as usize;
            if p == 0 {
                return false;
            }
            for j in n..i {
                let q = self.ids[words[j]] as usize;
                let h = flip(g.t[f.ord[i] as usize][f.ord[j] as usize], f.reverse);
                value &= self.mask[4 * (p * self.width + q) + h as usize - 1];
                if value == 0 {
                    return false;
                }
            }
        }
        true
    }
}
fn project(g: &Board, p: usize, n: usize) -> usize {
    (0..n).map(|i| ((g.t[i][p] - 1) as usize) << (2 * i)).sum()
}
fn project_frame(g: &Board, f: Frame) -> [usize; 12] {
    let mut words = [0; 12];
    for i in 6..g.n {
        for j in 0..6 {
            let h = flip(g.t[f.ord[j] as usize][f.ord[i] as usize], f.reverse);
            words[i] |= ((h - 1) as usize) << (2 * j);
        }
    }
    words
}
fn pivot(
    g: &Board,
    mut f: Frame,
    mut w: [usize; 12],
    n: usize,
    i: usize,
    k: usize,
) -> (Frame, [usize; 12]) {
    f.ord.swap(n, i);
    w.swap(n, i);
    f.state = k;
    for j in n + 1..g.n {
        let h = flip(g.t[f.ord[n] as usize][f.ord[j] as usize], f.reverse);
        w[j] |= ((h - 1) as usize) << (2 * n);
    }
    (f, w)
}

// Each sweep uses an immutable snapshot of the preceding one. Distinct
// anchors have independent deletion clocks. Worker order cannot affect
// the resulting ranks or the traversal that emits the proof.
fn parallel_map<T: Send, R: Send>(mut jobs: Vec<T>, f: impl Fn(T) -> R + Sync) -> Vec<R> {
    let threads = std::env::var("CERTGEN_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
        .min(8)
        .min(jobs.len());
    if threads <= 1 {
        return jobs.into_iter().map(f).collect();
    }
    jobs.reverse();
    let jobs = std::sync::Mutex::new(jobs);
    std::thread::scope(|scope| {
        let mut workers = Vec::with_capacity(threads);
        for _ in 0..threads {
            workers.push(scope.spawn(|| {
                let mut out = Vec::new();
                loop {
                    let job = jobs.lock().unwrap().pop();
                    let Some(job) = job else {
                        break;
                    };
                    out.push(f(job));
                }
                out
            }));
        }
        workers
            .into_iter()
            .flat_map(|w| w.join().unwrap())
            .collect()
    })
}

impl Game {
    fn seed() -> Self {
        let mut game = Self {
            states: Vec::new(),
            views: std::array::from_fn(|_| Vec::new()),
            first7: SIX.len(),
            first8: 0,
        };
        for &(text, challenge) in SIX {
            let g = Board::parse(text);
            for reverse in [false, true] {
                for swap in [false, true] {
                    let t = |x: usize, y: usize| {
                        flip(
                            g.t[2 + (y ^ swap as usize)][4 + (x ^ reverse as usize)],
                            reverse,
                        )
                    };
                    let k = tag(t(0, 0), t(0, 1), t(1, 0), t(1, 1), g.t[4][5]);
                    game.views[k].push(View {
                        state: game.states.len(),
                        swap,
                        reverse,
                    });
                }
            }
            game.states
                .push(State::new(g, Some(Demand::parse(challenge)), Vec::new()));
        }
        for root in 0..game.first7 {
            let s = &game.states[root];
            let base = s.base;
            let rows = base.rows(s.next);
            for r in rows {
                let b = base.add(&r);
                if Neighbors::of(&b).crossing(b.n).is_some() {
                    continue;
                }
                let text = b.text();
                let need = SEVEN
                    .iter()
                    .find(|(t, _)| *t == text)
                    .map(|(_, d)| Demand::parse(d));
                let mut t = State::new(b, need, b.rows(None));
                if text == "311111123321342432241" || text == "311111123421332432214" {
                    t.lost = 2;
                } else {
                    t.init_links(None);
                }
                let index = game.states.len();
                game.states[root].child[code(&r, 6)] = index as u16;
                game.states.push(t);
            }
        }
        game.first8 = game.states.len();
        game
    }
    fn deepen(&mut self) {
        for root in self.first7..self.first8 {
            if self.states[root].lost != ALIVE {
                continue;
            }
            let d = self.states[root].next.unwrap();
            for p in 0..self.states[root].rows.len() {
                let s = &self.states[root];
                let r = s.rows[p];
                if s.dead[p] != ALIVE || !d.matches(&r) {
                    continue;
                }
                let mut ids = Vec::new();
                let mut rows = Vec::new();
                for (q, old) in s.rows.iter().enumerate() {
                    if s.dead[q] == ALIVE {
                        for h in 1..=4 {
                            if s.edge(p, q, h) == ALIVE {
                                let mut row = *old;
                                row[7] = h;
                                rows.push(row);
                                ids.push(q);
                            }
                        }
                    }
                }
                let mut t = State::new(s.base.add(&r), None, rows);
                t.init_links(Some((s, &ids)));
                let index = self.states.len();
                self.states[root].child[code(&r, 7)] = index as u16;
                self.states.push(t);
            }
        }
    }
    fn consistent(
        &self,
        g: &Board,
        grids: &[Projection],
        f: Frame,
        w: &[usize; 12],
        n: usize,
    ) -> bool {
        if n + 2 == g.n {
            let s = &self.states[f.state];
            let p = s.ids[w[n]] as usize;
            let q = s.ids[w[n + 1]] as usize;
            let h = flip(g.t[f.ord[n] as usize][f.ord[n + 1] as usize], f.reverse);
            return p != NONE
                && q != NONE
                && s.dead[p] == ALIVE
                && s.dead[q] == ALIVE
                && s.edge(p, q, h) == ALIVE;
        }
        if !grids[f.state].supports(g, &f, w, n) {
            return false;
        }
        let s = &self.states[f.state];
        for i in n..g.n {
            if s.next.unwrap().fits(w[i]) {
                let k = s.child[w[i]] as usize;
                if k == NONE || self.states[k].lost != ALIVE {
                    return false;
                }
                let (frame, words) = pivot(g, f, *w, n, i, k);
                if !self.consistent(g, grids, frame, &words, n + 1) {
                    return false;
                }
            }
        }
        true
    }
    fn round(&mut self, phase: u32) -> usize {
        let (start, depth) = if phase < 10 {
            (self.first7, 7)
        } else {
            (self.first8, 8)
        };
        if phase != 0 && phase != 10 {
            let projection: Vec<_> = (0..start)
                .map(|i| Projection::new(self, i, depth))
                .collect();
            let active = self
                .states
                .iter()
                .enumerate()
                .skip(start)
                .filter(|(_, s)| s.lost == ALIVE)
                .collect();
            let mut lost = parallel_map(active, |(index, s)| {
                let ids: Vec<_> = (0..s.rows.len()).filter(|&i| s.dead[i] == ALIVE).collect();
                let mut drop = Vec::new();
                for (j, &p) in ids.iter().enumerate() {
                    for &q in &ids[..=j] {
                        for h in 1..=4 {
                            if s.edge(p, q, h) != ALIVE || (p == q && h == 4) {
                                continue;
                            }
                            let g = s.pair(p, q, h);
                            if Neighbors::of(&g).frames(self, &g, |f| {
                                !self.consistent(&g, &projection, f, &project_frame(&g, f), 6)
                            }) {
                                drop.push(locate(p, q, h));
                            }
                        }
                    }
                }
                (index, drop)
            });
            lost.sort_unstable_by_key(|&(i, _)| i);
            for (i, indices) in lost {
                for k in indices {
                    self.states[i].links[k] = phase * STRIDE + 1;
                }
            }
        }
        let active = self.states[start..]
            .iter_mut()
            .filter(|s| s.lost == ALIVE)
            .collect();
        parallel_map(active, |s| {
            close(s, phase);
            usize::from(s.lost == ALIVE)
        })
        .into_iter()
        .sum()
    }
}

// The remainder extracts an ordinary game DAG. Only earlier losses can
// be used by a step. A missing profile in an eight-point frame has already
// been excluded in its seven-point prefix or by a crossing square.

#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
struct Claim {
    state: u16,
    p: u16,
    q: u16,
    h: u8,
}
impl Claim {
    fn root(k: usize) -> Self {
        Self {
            state: k as u16,
            ..Self::default()
        }
    }
    fn point(k: usize, p: usize) -> Self {
        Self {
            state: k as u16,
            p: (p + 1) as u16,
            ..Self::default()
        }
    }
    fn pair(k: usize, p: usize, q: usize, h: u8) -> Self {
        Self {
            state: k as u16,
            p: (p + 1) as u16,
            q: (q + 1) as u16,
            h,
        }
    }
    fn size(self, game: &Game) -> usize {
        if self.state == 0 {
            return 4;
        }
        game.states[self.state as usize].base.n + (self.p != 0) as usize + (self.q != 0) as usize
    }
    fn board(self, game: &Game) -> Board {
        let s = &game.states[self.state as usize];
        if self.q != 0 {
            s.pair(self.p as usize - 1, self.q as usize - 1, self.h)
        } else if self.p != 0 {
            s.base.add(&s.rows[self.p as usize - 1])
        } else {
            s.base
        }
    }
    fn rank(self, game: &Game) -> u32 {
        if self.state == 0 {
            return 0;
        }
        let s = &game.states[self.state as usize];
        if self.q != 0 {
            s.edge(self.p as usize - 1, self.q as usize - 1, self.h)
        } else if self.p != 0 {
            s.dead[self.p as usize - 1]
        } else {
            s.lost
        }
    }
}
#[derive(Clone, Copy, Default)]
struct Reference {
    claim: Claim,
    ord: Row,
    reverse: bool,
}
impl Game {
    fn descend(
        &self,
        g: &Board,
        f: Frame,
        words: &[usize; 12],
        n: usize,
        visit: &mut impl FnMut(Reference) -> bool,
    ) -> bool {
        let k = f.state;
        let s = &self.states[k];
        let make = |claim, ord| Reference {
            claim,
            ord,
            reverse: f.reverse,
        };
        if n >= 7 {
            if visit(make(Claim::root(k), f.ord)) {
                return true;
            }
            let mut ids = [NONE; 12];
            for i in n..g.n {
                let p = s.ids[words[i]] as usize;
                if p == NONE {
                    continue;
                }
                ids[i] = p;
                let mut ord = f.ord;
                ord[n] = f.ord[i];
                if visit(make(Claim::point(k, p), ord)) {
                    return true;
                }
                for (j, &q) in ids.iter().enumerate().take(i).skip(n) {
                    if q != NONE {
                        let h = flip(g.t[f.ord[i] as usize][f.ord[j] as usize], f.reverse);
                        let mut order = ord;
                        order[n + 1] = f.ord[j];
                        let claim = if p < q || (p == q && h == 4) {
                            order.swap(n, n + 1);
                            Claim::pair(k, q, p, rev(h))
                        } else {
                            Claim::pair(k, p, q, h)
                        };
                        if visit(make(claim, order)) {
                            return true;
                        }
                    }
                }
            }
        }
        if let Some(d) = s.next {
            for i in n..g.n {
                if d.fits(words[i]) {
                    let j = s.child[words[i]] as usize;
                    if j == NONE {
                        continue;
                    }
                    let (v, w) = pivot(g, f, *words, n, i, j);
                    if self.descend(g, v, &w, n + 1, visit) {
                        return true;
                    }
                }
            }
        }
        false
    }
    fn references(&self, g: &Board, mut visit: impl FnMut(Reference) -> bool) {
        let nb = Neighbors::of(g);
        if let Some(ord) = nb.crossing(g.n) {
            visit(Reference {
                claim: Claim::default(),
                ord,
                reverse: false,
            });
        } else {
            nb.frames(self, g, |f| {
                self.descend(g, f, &project_frame(g, f), 6, &mut visit)
            });
        }
    }
}

// Each saved reference maps the earlier line directly into this board.
// Composing these maps removes all alias steps from the final stream.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Saved {
    id: u32,
    ord: Row,
    reverse: bool,
}
impl Saved {
    fn new(id: u32, n: usize) -> Self {
        let mut ord = [255; 12];
        for (i, c) in ord[..n].iter_mut().enumerate() {
            *c = i as u8;
        }
        Self {
            id,
            ord,
            reverse: false,
        }
    }
    fn map(mut self, ord: &Row, reverse: bool) -> Self {
        for i in &mut self.ord {
            if *i != 255 {
                *i = ord[*i as usize];
            }
        }
        self.reverse ^= reverse;
        self
    }
}
struct Step {
    g: Board,
    d: Demand,
    refs: Vec<Reference>,
}
struct Plan {
    step: Step,
    extra: Vec<(usize, Step)>,
}
struct Extract<F> {
    game: Game,
    emit: F,
    done: HashMap<Claim, Saved>,
    count: u32,
    line: String,
    atlases: Vec<Option<Atlas>>,
    cache: ReplyCache,
}
impl<F: FnMut(&str)> Extract<F> {
    fn best(&self, g: &Board, bound: u32) -> Option<Reference> {
        let mut value = u32::MAX;
        let mut answer = None;
        self.game.references(g, |r| {
            let rank = r.claim.rank(&self.game);
            if rank < bound && (rank != 0 || r.claim.state == 0) {
                let score = if self.done.contains_key(&r.claim) {
                    0
                } else {
                    r.claim.size(&self.game) as u32 * 40 + 32 - rank.leading_zeros()
                };
                if score < value {
                    value = score;
                    answer = Some(r);
                }
            }
            value == 0
        });
        answer
    }
    fn cost(&self, r: Reference) -> usize {
        if self.done.contains_key(&r.claim) {
            5
        } else {
            6 + r.claim.size(&self.game)
        }
    }
    fn write(&mut self, g: Board, d: Demand, refs: Vec<Saved>) -> Saved {
        let id = self.count;
        self.count += 1;
        self.line.clear();
        write!(
            self.line,
            "{id} {} {} {}{}{}{}",
            g.n,
            g.text(),
            (48 + d.i as u8) as char,
            (48 + d.j as u8) as char,
            d.a,
            d.b
        )
        .unwrap();
        let mut used = Vec::new();
        for r in refs {
            if used.contains(&r) {
                continue;
            }
            used.push(r);
            write!(self.line, " {}{}", r.id, if r.reverse { '-' } else { '+' }).unwrap();
            for &c in &r.ord {
                if c != 255 {
                    self.line.push((97 + c) as char);
                }
            }
        }
        (self.emit)(&self.line);
        Saved::new(id, g.n)
    }
    fn projection(&self, g: Board, bound: u32) -> Option<Plan> {
        let mut result = None;
        Neighbors::of(&g).frames(&self.game, &g, |f| {
            let s = &self.game.states[f.state];
            let d = s.next.unwrap().map(&f.ord, f.reverse);
            if !d.paid(&g) {
                result = self.pivot_plan(g, d, f, bound, bound >= 10 * STRIDE);
                return result.is_some();
            }
            if bound < 10 * STRIDE {
                return false;
            }
            let words = project_frame(&g, f);
            for i in 6..g.n {
                if s.next.unwrap().fits(words[i]) {
                    let j = s.child[words[i]] as usize;
                    if j == NONE {
                        continue;
                    }
                    if let Some(d2) = self.game.states[j].next {
                        let mut v = f;
                        v.ord.swap(6, i);
                        let d2 = d2.map(&v.ord, v.reverse);
                        if !d2.paid(&g) {
                            result = self.pivot_plan(g, d2, v, bound, false);
                            if result.is_some() {
                                return true;
                            }
                        }
                    }
                }
            }
            false
        });
        result
    }
    fn pivot_plan(&self, g: Board, d: Demand, f: Frame, bound: u32, nested: bool) -> Option<Plan> {
        let mut plan = Plan {
            step: Step {
                g,
                d,
                refs: Vec::new(),
            },
            extra: Vec::new(),
        };
        for r in g.rows(Some(d)) {
            let b = g.add(&r);
            if let Some(reference) = self.best(&b, bound) {
                plan.step.refs.push(reference);
                continue;
            }
            if !nested {
                return None;
            }
            // Put the new witness in position six of the auxiliary step,
            // so its own demand never needs to index vertex ten.
            let mut ord = f.ord;
            ord.copy_within(6..g.n, 7);
            ord[6] = g.n as u8;
            let mut c = Board::default();
            c.n = b.n;
            for i in 0..c.n {
                for j in 0..i {
                    c.link(j, i, flip(b.t[ord[j] as usize][ord[i] as usize], f.reverse));
                }
            }
            let k = self.game.states[f.state].child[project(&c, 6, 6)] as usize;
            if k == NONE {
                return None;
            }
            let d2 = self.game.states[k].next?;
            if d2.paid(&c) {
                return None;
            }
            let mut sub = Step {
                g: c,
                d: d2,
                refs: Vec::new(),
            };
            for t in c.rows(Some(d2)) {
                sub.refs.push(self.best(&c.add(&t), bound)?);
            }
            plan.extra.push((plan.step.refs.len(), sub));
            plan.step.refs.push(Reference {
                ord,
                reverse: f.reverse,
                claim: Claim::default(),
            });
        }
        Some(plan)
    }
}

// During extraction, consider the short winning challenges first. With
// two external points, group all triangle-consistent replies by the two
// incident labels, then count eligible anchor profiles in parallel.
type Five = [u64; 5];
struct Atlas {
    rows: Vec<Row>,
    by_label: Vec<[Five; 8]>,
}
struct Word {
    p: Five,
    q: Five,
    left: Five,
    right: Five,
    any: u64,
}
impl Atlas {
    fn new(g: &Board) -> Self {
        let rows = g.rows(None);
        let mut by_label = vec![[[0; 5]; 8]; rows.len().div_ceil(64)];
        for (i, r) in rows.iter().enumerate() {
            for j in 0..g.n {
                by_label[i / 64][j][r[j] as usize] |= 1 << (i % 64);
            }
        }
        Self { rows, by_label }
    }
    fn choices(flags: &[Five; 8], r: &Row, n: usize) -> Five {
        let all = flags[0][1] | flags[0][2] | flags[0][3] | flags[0][4];
        let mut v = [all; 5];
        for (i, &h) in r[..n].iter().enumerate() {
            let labels = flags[i];
            match h {
                1 => {
                    v[1] &= !labels[2];
                    v[2] &= !labels[1];
                }
                2 => v[1] &= !labels[1],
                3 => {
                    v[3] &= !labels[3];
                    v[4] &= !(labels[3] | labels[4]);
                }
                4 => {
                    v[4] &= !labels[4];
                    v[3] &= !(labels[3] | labels[4]);
                }
                _ => unreachable!(),
            }
        }
        v
    }
}
struct ReplyCache {
    epoch: u32,
    entries: Vec<(u32, Reference, usize)>,
}
impl ReplyCache {
    fn new() -> Self {
        Self {
            epoch: 0,
            entries: Vec::new(),
        }
    }
}

impl<F: FnMut(&str)> Extract<F> {
    fn short(&self, g: Board, bound: u32) -> Option<Step> {
        let rows = g.rows(None);
        let mut order: Vec<_> = g
            .demands()
            .into_iter()
            .map(|d| (rows.iter().filter(|p| d.matches(p)).count(), d))
            .collect();
        order.sort_by_key(|v| v.0);
        let mut score = usize::MAX;
        let mut answer = None;
        'trial: for (sz, d) in order {
            if sz * 5 >= score {
                break;
            }
            let mut value = 0;
            let mut refs = Vec::new();
            for row in &rows {
                if d.matches(row) {
                    let Some(r) = self.best(&g.add(row), bound) else {
                        continue 'trial;
                    };
                    value += self.cost(r);
                    if value >= score {
                        continue 'trial;
                    }
                    refs.push(r);
                }
            }
            score = value;
            answer = Some(Step { g, d, refs });
        }
        answer
    }
    fn pair_step(&mut self, c: Claim, g: Board, bound: u32) -> Option<Step> {
        let state = c.state as usize;
        let s = &self.game.states[state];
        let n = s.base.n;
        let atlas = self.atlases[state].get_or_insert_with(|| Atlas::new(&s.base));
        let mut counts = [[0usize; 5]; 5];
        let pairs: Vec<_> = (1..=4)
            .flat_map(|a| (1..=4).map(move |b| (a, b)))
            .filter(|&(a, b)| ok(c.h, a, b))
            .collect();
        let mut masks = Vec::with_capacity(atlas.by_label.len());
        for flags in &atlas.by_label {
            let p = Atlas::choices(flags, &s.rows[c.p as usize - 1], n);
            let q = Atlas::choices(flags, &s.rows[c.q as usize - 1], n);
            let mut u = Word {
                p,
                q,
                left: [0; 5],
                right: [0; 5],
                any: 0,
            };
            for &(a, b) in &pairs {
                let (a, b) = (a as usize, b as usize);
                let z = p[a] & q[b];
                counts[a][b] += z.count_ones() as usize;
                u.left[a] |= z;
                u.right[b] |= z;
                u.any |= z;
            }
            masks.push(u);
        }
        let mut order = Vec::new();
        for d in g.demands() {
            let i = d.i;
            let j = d.j;
            let a = d.a as usize;
            let b = d.b as usize;
            let size = if i == n {
                counts[a][b]
            } else {
                masks
                    .iter()
                    .zip(&atlas.by_label)
                    .map(|(m, t)| {
                        let v = if j < n {
                            m.any & t[j][b]
                        } else if j == n {
                            m.left[b]
                        } else {
                            m.right[b]
                        };
                        (v & t[i][a]).count_ones() as usize
                    })
                    .sum()
            };
            order.push((size, d));
        }
        order.sort_by_key(|v| v.0);
        let mut paid = [[[[false; 5]; 5]; 12]; 12];
        self.cache.epoch += 1;
        let limit = 16 * atlas.rows.len();
        if self.cache.entries.len() < limit {
            self.cache
                .entries
                .resize(limit, (0, Reference::default(), 0));
        }
        let atlas = self.atlases[state].as_ref().unwrap();
        let mut answer = None;
        let mut score = usize::MAX;
        'trial: for (sz, d) in order {
            if sz * 5 >= score {
                break;
            }
            if paid[d.i][d.j][d.a as usize][d.b as usize] {
                continue;
            }
            let mut value = 0;
            let mut refs = Vec::new();
            for &(a, b) in &pairs {
                if d.i == n && d.a != a || d.j == n && d.b != a || d.j == n + 1 && d.b != b {
                    continue;
                }
                for (t, (mask, flags)) in masks.iter().zip(&atlas.by_label).enumerate() {
                    let mut z = mask.p[a as usize] & mask.q[b as usize];
                    if d.i < n {
                        z &= flags[d.i][d.a as usize];
                    }
                    if d.j < n {
                        z &= flags[d.j][d.b as usize];
                    }
                    while z != 0 {
                        let j = 64 * t + z.trailing_zeros() as usize;
                        z &= z - 1;
                        let k = 16 * j + 4 * a as usize + b as usize - 5;
                        let (epoch, mut r, mut cost) = self.cache.entries[k];
                        if epoch != self.cache.epoch {
                            let mut row = atlas.rows[j];
                            row[n] = a;
                            row[n + 1] = b;
                            let Some(v) = self.best(&g.add(&row), bound) else {
                                for x in 0..g.n {
                                    for y in x + 1..g.n {
                                        paid[x][y][row[x] as usize][row[y] as usize] = true;
                                    }
                                }
                                continue 'trial;
                            };
                            r = v;
                            cost = self.cost(r);
                            self.cache.entries[k] = (self.cache.epoch, r, cost);
                        }
                        value += cost;
                        if value >= score {
                            continue 'trial;
                        }
                        refs.push(r);
                    }
                }
            }
            score = value;
            answer = Some(Step { g, d, refs });
        }
        answer
    }
}

enum Task {
    Prove(Claim),
    Alias(Claim, Reference),
    Emit(Claim, Plan),
}

impl<F: FnMut(&str)> Extract<F> {
    fn new(game: Game, mut emit: F) -> Self {
        emit("0 4 311113 -");
        let atlases = game.states.iter().map(|_| None).collect();
        let mut done = HashMap::new();
        done.insert(Claim::default(), Saved::new(0, 4));
        Self {
            game,
            emit,
            done,
            count: 1,
            line: String::new(),
            atlases,
            cache: ReplyCache::new(),
        }
    }
    fn plan(&mut self, c: Claim, g: Board, rank: u32) -> Plan {
        if rank % STRIDE == 1 {
            if let Some(plan) = self.projection(g, rank) {
                return plan;
            }
        }
        let step = if c.q != 0 {
            self.pair_step(c, g, rank)
        } else {
            self.short(g, rank)
        };
        if let Some(step) = step {
            return Plan {
                step,
                extra: Vec::new(),
            };
        }
        self.projection(g, rank)
            .unwrap_or_else(|| panic!("missing demand for {} at {rank}", g.text()))
    }
    fn resolve(&self, r: Reference) -> Saved {
        self.done[&r.claim].map(&r.ord, r.reverse)
    }
    fn finish_plan(&mut self, plan: Plan) -> Saved {
        let mut refs: Vec<_> = plan.step.refs.iter().map(|&r| self.resolve(r)).collect();
        for (i, step) in plan.extra {
            let sub = step.refs.into_iter().map(|r| self.resolve(r)).collect();
            let h = self.write(step.g, step.d, sub);
            let r = plan.step.refs[i];
            refs[i] = h.map(&r.ord, r.reverse);
        }
        self.write(plan.step.g, plan.step.d, refs)
    }
    fn prove(&mut self, root: Claim) {
        let mut tasks = vec![Task::Prove(root)];
        while let Some(task) = tasks.pop() {
            match task {
                Task::Prove(c) => {
                    if self.done.contains_key(&c) {
                        continue;
                    }
                    let rank = c.rank(&self.game);
                    assert!(rank > 0 && rank < ALIVE);
                    let g = c.board(&self.game);
                    if let Some(r) = self.best(&g, rank) {
                        tasks.push(Task::Alias(c, r));
                        tasks.push(Task::Prove(r.claim));
                    } else {
                        let plan = self.plan(c, g, rank);
                        let mut needs = Vec::new();
                        let mut nested = plan.extra.iter().peekable();
                        for (i, r) in plan.step.refs.iter().enumerate() {
                            if nested.peek().is_some_and(|(j, _)| *j == i) {
                                needs.extend(nested.next().unwrap().1.refs.iter().map(|r| r.claim));
                            } else {
                                needs.push(r.claim);
                            }
                        }
                        tasks.push(Task::Emit(c, plan));
                        for k in needs.into_iter().rev() {
                            if !self.done.contains_key(&k) {
                                tasks.push(Task::Prove(k));
                            }
                        }
                    }
                }
                Task::Alias(c, r) => {
                    self.done.insert(c, self.resolve(r));
                }
                Task::Emit(c, plan) => {
                    let result = self.finish_plan(plan);
                    self.done.insert(c, result);
                }
            }
        }
    }
    fn finish_root(&mut self, i: usize) -> Saved {
        let s = &self.game.states[i];
        let g = s.base;
        let d = s.next.unwrap();
        assert!(!d.paid(&g));
        let mut refs = Vec::new();
        for row in g.rows(Some(d)) {
            let b = g.add(&row);
            let r = self
                .best(&b, ALIVE)
                .unwrap_or_else(|| panic!("no proof for {}", b.text()));
            self.prove(r.claim);
            refs.push(self.resolve(r));
        }
        self.write(g, d, refs)
    }
    fn run(&mut self) {
        for i in self.game.first7..self.game.first8 {
            if self.game.states[i].lost == ALIVE {
                let proof = self.finish_root(i);
                self.done.insert(Claim::root(i), proof);
                self.game.states[i].lost = ALIVE - 1;
            }
        }
        let groups: Vec<_> = (0..self.game.first7).map(|i| self.finish_root(i)).collect();
        let g = Board::parse("311111");
        let left = Demand::parse("0112");
        let right = Demand::parse("0121");
        let mut left_refs = Vec::new();
        for row in g.rows(Some(left)) {
            let b = g.add(&row);
            let mut right_refs = Vec::new();
            for r in b.rows(Some(right)) {
                let c = b.add(&r);
                assert!(Neighbors::of(&c).frames(&self.game, &c, |f| {
                    right_refs.push(groups[f.state].map(&f.ord, f.reverse));
                    true
                }));
            }
            left_refs.push(self.write(b, right, right_refs));
        }
        self.write(g, left, left_refs);
    }
}

pub(super) fn generate(emit: impl FnMut(&str)) {
    let mut game = Game::seed();
    for phase in 0..10 {
        game.round(phase);
    }
    game.deepen();
    for phase in 10..=14 {
        if game.round(phase) == 0 {
            break;
        }
    }
    assert!(game.states[game.first8..].iter().all(|s| s.lost != ALIVE));
    Extract::new(game, emit).run();
}
