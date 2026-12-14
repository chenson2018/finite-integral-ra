//! Eliminate crossing squares by playing over a sequence of small frames.
//!
//! Start with u→v and c→d, with all four cross links labelled a. Each
//! endpoint i has a witness adjacent to i by a and to its mate by b.
//! Its links to the other central pair are forced by the triangle table.
//! A frame keeps the central square and any subset of these four witnesses.
//! Outside a frame we keep all possible profiles of individual points and
//! the possible labels between two points of given profiles. Each time a
//! demand has no remaining witness we record a strictly increasing rank.
//! Changes of frame may expose earlier losses. Only the final backwards
//! traversal needs to keep actual proof steps.

use std::collections::HashMap;
use std::fmt::Write;

type Label = u8;
type Profile = [Label; 11];
type Order = [usize; 11];
const LIVE: u32 = u32::MAX;
const NONE: usize = usize::MAX;
fn rev(a: Label) -> Label {
    match a {
        3 => 4,
        4 => 3,
        _ => a,
    }
}

// Arguments are xy, xz, yz. The two forbidden configurations are a,a,b
// in any order and a transitive triangle of arrows.
fn legal(h: Label, a: Label, b: Label) -> bool {
    if h + a + b == 4 && h * a * b == 2 {
        return false;
    }
    h.min(a).min(b) < 3 || (h == b && a != b)
}

#[derive(Clone, Copy, Default)]
struct Board {
    n: usize,
    t: [Profile; 11],
}
impl Board {
    fn set(&mut self, i: usize, j: usize, a: Label) {
        self.t[i][j] = a;
        self.t[j][i] = rev(a);
    }
    fn push(&mut self, p: Profile) {
        for (i, &a) in p[..self.n].iter().enumerate() {
            self.set(i, self.n, a);
        }
        self.n += 1;
    }
    fn code(&self) -> String {
        (1..self.n)
            .flat_map(|j| (0..j).map(move |i| char::from(b'0' + self.t[i][j])))
            .collect()
    }
    fn rows(&self) -> Vec<Profile> {
        fn rec(g: &Board, p: &mut Profile, i: usize, out: &mut Vec<Profile>) {
            if i == g.n {
                out.push(*p);
                return;
            }
            for x in 1..=4 {
                if (0..i).all(|j| legal(g.t[j][i], p[j], x)) {
                    p[i] = x;
                    rec(g, p, i + 1, out);
                }
            }
        }
        let mut out = Vec::new();
        rec(self, &mut [0; 11], 0, &mut out);
        out
    }
    fn demands(&self) -> Vec<Demand> {
        let mut v = Vec::new();
        for i in 0..self.n {
            for j in i + 1..self.n {
                for a in 1..=4 {
                    for b in 1..=4 {
                        if legal(self.t[i][j], a, b)
                            && !(0..self.n).any(|k| self.t[i][k] == a && self.t[j][k] == b)
                        {
                            v.push(Demand { i, j, a, b });
                        }
                    }
                }
            }
        }
        v
    }
}

#[derive(Clone, Copy)]
struct Demand {
    i: usize,
    j: usize,
    a: Label,
    b: Label,
}

struct Frame {
    base: Board,
    profiles: Vec<Profile>,
    index: Vec<usize>,
    root: u32,
    point: Vec<u32>,
    pair: Vec<u32>,
}
impl Frame {
    fn new(base: Board) -> Self {
        let profiles = base.rows();
        let n = profiles.len();
        assert!(n <= 1024);
        let mut index = vec![NONE; 1 << (2 * base.n)];
        for (p, v) in profiles.iter().enumerate() {
            let k = (0..base.n)
                .map(|i| usize::from(v[i] - 1) << (2 * i))
                .sum::<usize>();
            index[k] = p;
        }
        let mut f = Self {
            base,
            profiles,
            index,
            root: LIVE,
            point: vec![LIVE; n],
            pair: vec![LIVE; 4 * n * n],
        };
        for p in 0..n {
            for q in 0..=p {
                for h in 1..=4 {
                    if (0..base.n).any(|i| !legal(h, rev(f.profiles[p][i]), rev(f.profiles[q][i])))
                    {
                        f.remove(p, q, h, 0);
                    }
                }
            }
        }
        f
    }
    fn pos(&self, p: usize, q: usize, h: Label) -> usize {
        4 * (p * self.profiles.len() + q) + usize::from(h) - 1
    }
    fn remove(&mut self, p: usize, q: usize, h: Label, r: u32) {
        let i = self.pos(p, q, h);
        let j = self.pos(q, p, rev(h));
        self.pair[i] = r;
        self.pair[j] = r;
    }
    fn board(&self, p: usize, q: usize, h: Label) -> Board {
        let mut g = self.base;
        if p != NONE {
            g.push(self.profiles[p]);
        }
        if q != NONE {
            let mut row = self.profiles[q];
            row[self.base.n] = h;
            g.push(row);
        }
        g
    }
}

#[derive(Clone, Copy)]
struct View {
    frame: usize,
    perm: [usize; 8],
    reverse: bool,
}

struct Search {
    frames: Vec<Frame>,
    views: Vec<Vec<View>>,
    rank: u32,
}
#[derive(Clone, Copy)]
struct Link {
    k: usize,
    p: usize,
    q: usize,
    h: Label,
}
impl Link {
    fn root(k: usize) -> Self {
        Self {
            k,
            p: NONE,
            q: NONE,
            h: 0,
        }
    }
    fn rank(self, s: &Search) -> u32 {
        let f = &s.frames[self.k];
        if self.p == NONE {
            f.root
        } else if self.q == NONE {
            f.point[self.p]
        } else {
            f.pair[f.pos(self.p, self.q, self.h)]
        }
    }
    fn size(self, s: &Search) -> usize {
        s.frames[self.k].base.n + usize::from(self.p != NONE) + usize::from(self.q != NONE)
    }
}

fn tag(t: &[[Label; 11]; 11], ord: &Order, mask: usize, reverse: bool) -> usize {
    let mut key = 256 * mask;
    for i in 0..2 {
        for j in 2..4 {
            if mask >> i & 1 != 0 && mask >> j & 1 != 0 {
                let v = t[ord[4 + i]][ord[4 + j]];
                let x = if reverse { rev(v) } else { v };
                key |= usize::from(x - 1) << (2 * (2 * i + j - 2));
            }
        }
    }
    key
}

impl Search {
    fn new() -> Self {
        let mut s = Self {
            frames: vec![],
            views: vec![vec![]; 4096],
            rank: 1,
        };
        for n in 4..=8 {
            for mask in 0usize..16 {
                if mask.count_ones() + 4 != n {
                    continue;
                }
                for c in 0..256 {
                    if !s.views[256 * mask + c].is_empty() {
                        continue;
                    }
                    let mut base = Board {
                        n: 4,
                        ..Board::default()
                    };
                    for j in 1..4 {
                        for i in 0..j {
                            base.set(i, j, if i ^ j == 1 { 3 } else { 1 });
                        }
                    }
                    let mut ids = [0; 4];
                    let mut bits = 0;
                    for i in 0..4 {
                        if mask >> i & 1 != 0 {
                            ids[i] = base.n;
                            let mut r = [0; 11];
                            for (j, v) in r.iter_mut().enumerate().take(4) {
                                *v = if i == j {
                                    1
                                } else if i ^ j == 1 {
                                    2
                                } else {
                                    4 - (j & 1) as u8
                                };
                            }
                            for j in 0..i {
                                if mask >> j & 1 != 0 {
                                    r[ids[j]] = if i ^ j == 1 {
                                        2
                                    } else {
                                        let sh = 2 * (2 * j + i - 2);
                                        bits |= 3 << sh;
                                        1 + ((c >> sh) & 3) as u8
                                    };
                                }
                            }
                            base.push(r);
                        }
                    }
                    let t = &base.t;
                    if c & !bits != 0
                        || (0..base.n).any(|i| {
                            (0..i).any(|j| (0..j).any(|k| !legal(t[i][j], t[i][k], t[j][k])))
                        })
                    {
                        continue;
                    }
                    // Exchanging the arrows or reversing all arrows and swapping their ends.
                    for flip in 0..4 {
                        let mut ord = [0; 11];
                        let mut m = 0;
                        let mut perm = [0; 8];
                        let mut z = 4;
                        for i in 0..4 {
                            perm[i] = i ^ flip;
                            if mask >> i & 1 != 0 {
                                m |= 1 << (i ^ flip);
                                ord[4 + (i ^ flip)] = ids[i];
                                perm[z] = 4 + (i ^ flip);
                                z += 1;
                            }
                        }
                        let reverse = flip & 1 != 0;
                        s.views[tag(t, &ord, m, reverse)].push(View {
                            frame: s.frames.len(),
                            perm,
                            reverse,
                        });
                    }
                    s.frames.push(Frame::new(base));
                }
            }
        }
        s
    }
}

fn members(mut bits: usize) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if bits == 0 {
            return None;
        }
        let i = bits.trailing_zeros() as usize;
        bits &= bits - 1;
        Some(i)
    })
}

impl Search {
    // Visit every way this board can already contain a losing position,
    // including by choosing a different square or different witnesses.
    fn links(
        &self,
        g: &Board,
        limit: usize,
        mut accept: impl FnMut(Link, &Order, bool) -> bool,
    ) -> bool {
        let (mut a, mut b, mut out) = ([0usize; 11], [0usize; 11], [0usize; 11]);
        for i in 0..g.n {
            for j in 0..g.n {
                match g.t[i][j] {
                    1 => a[i] |= 1 << j,
                    2 => b[i] |= 1 << j,
                    3 => out[i] |= 1 << j,
                    _ => {}
                }
            }
        }
        for u in 0..g.n {
            for v in members(out[u]) {
                let both = a[u] & a[v];
                for c in members(both & (!1usize << u)) {
                    for d in members(both & out[c]) {
                        let mut map = [0; 11];
                        map[..4].copy_from_slice(&[u, v, c, d]);
                        let sides = [a[u] & b[v], a[v] & b[u], a[c] & b[d], a[d] & b[c]];
                        let available =
                            (0..4).fold(0, |m, i| m | (usize::from(sides[i] != 0) << i));
                        let mut m = available;
                        loop {
                            let n = 4 + m.count_ones() as usize;
                            if n <= limit {
                                let mut choices = [0; 4];
                                for i in 0..4 {
                                    choices[i] = if m >> i & 1 != 0 { sides[i] } else { 1 << g.n };
                                }
                                for x in members(choices[0]) {
                                    for y in members(choices[1]) {
                                        for z in members(choices[2]) {
                                            for w in members(choices[3]) {
                                                map[4..8].copy_from_slice(&[x, y, z, w]);
                                                let used =
                                                    map[..8].iter().fold(0, |s, &p| s | (1 << p));
                                                let left =
                                                    ((1 << g.n) - 1) ^ (used & ((1 << g.n) - 1));
                                                for view in &self.views[tag(&g.t, &map, m, false)] {
                                                    let k = view.frame;
                                                    let r = view.reverse;
                                                    let f = &self.frames[k];
                                                    let mut ord = [0; 11];
                                                    for i in 0..n {
                                                        ord[i] = map[view.perm[i]];
                                                    }
                                                    if accept(Link::root(k), &ord, r) {
                                                        return true;
                                                    }
                                                    let mut ps = [0; 11];
                                                    for i in members(left) {
                                                        let mut id = 0;
                                                        for (j, &p) in ord[..n].iter().enumerate() {
                                                            let l = g.t[p][i];
                                                            let h = if r { rev(l) } else { l };
                                                            id |= usize::from(h - 1) << (2 * j);
                                                        }
                                                        ps[i] = f.index[id];
                                                        ord[n] = i;
                                                        if accept(
                                                            Link {
                                                                k,
                                                                p: ps[i],
                                                                q: NONE,
                                                                h: 0,
                                                            },
                                                            &ord,
                                                            r,
                                                        ) {
                                                            return true;
                                                        }
                                                        for j in members(left & ((1 << i) - 1)) {
                                                            let l = g.t[i][j];
                                                            let h = if r { rev(l) } else { l };
                                                            ord[n + 1] = j;
                                                            if accept(
                                                                Link {
                                                                    k,
                                                                    p: ps[i],
                                                                    q: ps[j],
                                                                    h,
                                                                },
                                                                &ord,
                                                                r,
                                                            ) {
                                                                return true;
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if m == 0 {
                                break;
                            }
                            m = (m - 1) & available;
                        }
                    }
                }
            }
        }
        false
    }
    fn forbidden(&self, g: &Board, limit: usize) -> bool {
        self.links(g, limit, |a, _, _| a.rank(self) < LIVE)
    }
}

// Sets of possible witness profiles. Indices in the relation masks are
// labels 1 through 4, always directed from the old point to the witness.
#[derive(Clone, Copy, Default)]
struct Set([u64; 16]);
impl Set {
    fn put(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64);
    }
    fn clear(&mut self, i: usize) {
        self.0[i / 64] &= !(1 << (i % 64));
    }
    fn has(&self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 != 0
    }
    #[inline]
    fn any(&self, b: &Set) -> bool {
        self.0.iter().zip(&b.0).any(|(&x, &y)| x & y != 0)
    }
    #[inline]
    fn or(&mut self, b: &Set) {
        for i in 0..16 {
            self.0[i] |= b.0[i];
        }
    }
    #[inline]
    fn and(&self, b: &Set) -> Set {
        let mut c = Self::default();
        for i in 0..16 {
            c.0[i] = self.0[i] & b.0[i];
        }
        c
    }
}
type Palette = [Set; 5];
struct Local {
    active: Set,
    fixed: [Palette; 8],
    possible: Vec<Palette>,
    old: Vec<Set>,
    more: Vec<Vec<Demand>>,
}
impl Local {
    fn valid(&self, f: &Frame, p: usize, q: usize, h: Label) -> bool {
        let mut u = Palette::default();
        let mut v = Palette::default();
        let mut all = Set::default();
        let (px, qx) = (&f.profiles[p], &f.profiles[q]);
        for a in 1..=4 {
            for b in 1..=4 {
                if !legal(h, a, b) {
                    continue;
                }
                let t = self.possible[p][a as usize].and(&self.possible[q][b as usize]);
                if t.0 == [0; 16] && !(0..f.base.n).any(|i| px[i] == rev(a) && qx[i] == rev(b)) {
                    return false;
                }
                u[a as usize].or(&t);
                v[b as usize].or(&t);
                all.or(&t);
            }
        }
        for &(i, j, l, ref masks) in &[(p, q, h, &u), (q, p, rev(h), &v)] {
            for &Demand { i: x, a, b, .. } in &self.more[i] {
                if (f.profiles[j][x] != a || l != b)
                    && !self.fixed[x][a as usize].any(&masks[b as usize])
                {
                    return false;
                }
            }
        }
        self.old.iter().all(|t| t.has(p) || t.has(q) || t.any(&all))
    }
    fn point_valid(&self, p: usize) -> bool {
        for &Demand { i, a, b, .. } in &self.more[p] {
            if !self.fixed[i][a as usize].any(&self.possible[p][b as usize]) {
                return false;
            }
        }
        let mut all = Set::default();
        for k in 1..5 {
            all.or(&self.possible[p][k]);
        }
        self.old.iter().all(|t| t.has(p) || t.any(&all))
    }
}
impl Search {
    fn filter(&mut self, k: usize, limit: usize, early: bool) {
        if self.frames[k].root != LIVE {
            return;
        }
        if self.forbidden(&self.frames[k].base, limit) {
            self.rank += 1;
            self.frames[k].root = self.rank;
            return;
        }
        let n = self.frames[k].base.n;
        let len = self.frames[k].profiles.len();
        let mut s = Local {
            active: Set::default(),
            fixed: [Palette::default(); 8],
            possible: vec![Palette::default(); len],
            old: vec![],
            more: vec![vec![]; len],
        };
        for p in 0..len {
            let f = &self.frames[k];
            if f.point[p] != LIVE {
                continue;
            }
            let g = f.board(p, NONE, 0);
            if self.forbidden(&g, limit) {
                self.rank += 1;
                self.frames[k].point[p] = self.rank;
                continue;
            }
            s.active.put(p);
            for i in 0..n {
                s.fixed[i][f.profiles[p][i] as usize].put(p);
            }
            s.more[p] = g.demands().into_iter().filter(|d| d.j == n).collect();
        }
        for d in self.frames[k].base.demands() {
            s.old
                .push(s.fixed[d.i][d.a as usize].and(&s.fixed[d.j][d.b as usize]));
        }
        for p in 0..len {
            if s.active.has(p) {
                for q in 0..=p {
                    if s.active.has(q) {
                        for h in 1..=4 {
                            let f = &self.frames[k];
                            if f.pair[f.pos(p, q, h)] != LIVE {
                                continue;
                            }
                            if !early && self.forbidden(&f.board(p, q, h), limit) {
                                self.rank += 1;
                                self.frames[k].remove(p, q, h, self.rank);
                                continue;
                            }
                            s.possible[p][h as usize].put(q);
                            s.possible[q][rev(h) as usize].put(p);
                        }
                    }
                }
            }
        }
        let f = &mut self.frames[k];
        let mut dirty = s.active;
        loop {
            let mut touched = Set::default();
            for p in 0..len {
                if s.active.has(p) && !s.point_valid(p) {
                    self.rank += 1;
                    f.point[p] = self.rank;
                    s.active.clear(p);
                    for q in 0..len {
                        for v in &mut s.possible[q][1..] {
                            if v.has(p) {
                                v.clear(p);
                                touched.put(q);
                            }
                        }
                    }
                }
            }
            if s.old.iter().any(|t| !t.any(&s.active)) {
                self.rank += 1;
                f.root = self.rank;
                return;
            }
            dirty.or(&touched);
            for p in 0..len {
                if !s.active.has(p) {
                    continue;
                }
                for q in 0..=p {
                    if !s.active.has(q) || (!dirty.has(p) && !dirty.has(q)) {
                        continue;
                    }
                    for h in 1..=4 {
                        if s.possible[p][h as usize].has(q) && !s.valid(f, p, q, h) {
                            self.rank += 1;
                            f.remove(p, q, h, self.rank);
                            s.possible[p][h as usize].clear(q);
                            s.possible[q][rev(h) as usize].clear(p);
                            touched.put(p);
                            touched.put(q);
                        }
                    }
                }
            }
            if touched.0 == [0; 16] {
                return;
            }
            dirty = touched;
        }
    }

    fn solve(&mut self) {
        for n in 4..=8 {
            for it in 0.. {
                let before = self.rank;
                for k in 0..self.frames.len() {
                    if self.frames[k].base.n == n {
                        self.filter(k, n, it == 0 && n < 7);
                    }
                }
                if it > 0 && before == self.rank {
                    break;
                }
            }
            if n >= 6 {
                loop {
                    let before = self.rank;
                    for k in 0..self.frames.len() {
                        if self.frames[k].base.n < n {
                            self.filter(k, n, false);
                        }
                    }
                    if before == self.rank {
                        break;
                    }
                }
            }
        }
        assert_ne!(self.frames[0].root, LIVE);
    }
}

// Reconstruct the part of the search used by the conclusion. Instead of
// storing justifications for all deleted tuples, replay the game backwards
// against the rank table. Every dependency must have strictly smaller rank.
#[derive(Clone, Copy)]
struct CopyRef {
    link: Link,
    order: Order,
    reverse: bool,
}
struct Extract<'a, F> {
    search: &'a Search,
    emit: F,
    done: HashMap<u32, usize>,
}
impl<F: FnMut(&str)> Extract<'_, F> {
    fn best(&self, g: &Board, bound: u32) -> Option<CopyRef> {
        let s = self.search;
        let mut chosen = None;
        let mut cost = u128::MAX;
        s.links(g, 8, |mut a, ord, reverse| {
            let r = a.rank(s);
            if r > 0 && r < bound {
                let n = a.size(s);
                // Prefer shared lemmas, then smaller and earlier ones.
                let score = if self.done.contains_key(&r) {
                    0
                } else {
                    u128::from(r + 1) << (10 * (n - 4))
                };
                if score < cost {
                    cost = score;
                    let mut order = *ord;
                    // Both directions are deleted at the same rank.
                    if a.q != NONE && (a.p < a.q || (a.p == a.q && a.h == 4)) {
                        std::mem::swap(&mut a.p, &mut a.q);
                        a.h = rev(a.h);
                        order.swap(n - 1, n - 2);
                    }
                    chosen = Some(CopyRef {
                        link: a,
                        order,
                        reverse,
                    });
                }
            }
            cost == 0
        });
        chosen
    }
    fn challenge(&self, g: &Board, bound: u32) -> (Demand, Vec<CopyRef>) {
        let rows = g.rows();
        let mut count = [[[[0usize; 5]; 5]; 11]; 11];
        for r in &rows {
            for i in 0..g.n {
                for j in i + 1..g.n {
                    count[i][j][r[i] as usize][r[j] as usize] += 1;
                }
            }
        }
        let size = |d: &Demand| count[d.i][d.j][d.a as usize][d.b as usize];
        let mut ds = g.demands();
        ds.sort_by_key(size);
        let mut cache = vec![None; rows.len()];
        let mut score = usize::MAX;
        let mut result = None;
        'demand: for d in ds {
            let mut cost = 5 * size(&d);
            if cost >= score {
                break;
            }
            let mut refs = Vec::new();
            for (idx, &p) in rows.iter().enumerate() {
                if p[d.i] != d.a || p[d.j] != d.b {
                    continue;
                }
                let Some(r) = *cache[idx].get_or_insert_with(|| {
                    let mut h = *g;
                    h.push(p);
                    self.best(&h, bound)
                }) else {
                    continue 'demand;
                };
                if !self.done.contains_key(&r.link.rank(self.search)) {
                    cost += 5 + r.link.size(self.search);
                    if cost >= score {
                        continue 'demand;
                    }
                }
                refs.push(r);
            }
            score = cost;
            result = Some((d, refs));
        }
        result.expect("no refuting move for a deleted board")
    }
    fn prove(&mut self, l: Link) {
        let rank = l.rank(self.search);
        if self.done.contains_key(&rank) {
            return;
        }
        let g = self.search.frames[l.k].board(l.p, l.q, l.h);
        let (step, refs) = if let Some(r) = self.best(&g, rank) {
            ("-".to_owned(), vec![r])
        } else {
            let (d, refs) = self.challenge(&g, rank);
            (format!("{}{}{}{}", d.i, d.j, d.a, d.b), refs)
        };
        for r in &refs {
            self.prove(r.link);
        }
        let id = self.done.len();
        self.done.insert(rank, id);
        let mut line = format!("{id} {} {} {step}", g.n, g.code());
        for r in refs {
            let idx = self.done[&r.link.rank(self.search)];
            write!(line, " {idx}{}", if r.reverse { '-' } else { '+' }).unwrap();
            for &i in &r.order[..r.link.size(self.search)] {
                line.push((b'a' + i as u8) as char);
            }
        }
        (self.emit)(&line);
    }
}

pub(super) fn generate(emit: impl FnMut(&str)) {
    let mut s = Search::new();
    s.solve();
    Extract {
        search: &s,
        emit,
        done: HashMap::new(),
    }
    .prove(Link::root(0));
}
