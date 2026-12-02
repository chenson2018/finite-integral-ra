//! The pebble game on the networks of an algebra with four diversity atoms, with sparse top
//! levels.
//!
//! A network on `n` points labels every pair of distinct points with a diversity atom, and it is
//! consistent when all its triangles are cycles. The game with `p` pebbles looks at the networks
//! on at most `p - 1` points and finds, in rounds, those that occur in no representation: a
//! network is dead when it contains a dead network, or when some cycle `(a, b, c)` on a pair
//! `i -> j` labelled `c`, which no point of the network witnesses, has only dead extensions by a
//! witness. A pair with `i = j` stands for the identity, with `b` the converse of `a`. For a
//! network of the top level an extension is dead when removing one of its old points leaves a
//! dead network of the top level. The algebra is not representable when the network on a single
//! point dies.
//!
//! The networks on at most 6 points are kept in bit sets that are indexed by their codes. A level
//! of 7 points is sparse: it is the sorted list of the isomorphism classes of the networks all of
//! whose subnetworks on 6 points survive the game with 7 pebbles, which is played first. With 9
//! pebbles a level of 8 points is sparse too: the classes of the networks all of whose
//! subnetworks on 7 points survive the game with 8 pebbles, which is played first. A sparse level
//! keeps the classes that die by a cycle in a hash set, and an extension is dead by a sparse level
//! when one of its subnetworks that contain the witness is such a class.
//!
//! Within a round the levels are checked from the top down, and the deaths of a level are
//! applied before the next lower level is checked: the orbits of the dead classes are cleared,
//! and so are the networks of the dense levels above that contain a network that died. So a
//! class that is found in round `r` on `n` points depends only on classes of earlier rounds and
//! on classes of round `r` on more points. The result does not depend on the number of threads.

use crate::catalog::Algebra;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

/// The labels of a network: `net[x][y]` is the atom from `x` to `y`, and `0` on the diagonal.
pub type Net = [[u8; 9]; 9];

/// A class of networks that occurs in no representation, found by the game.
///
/// `code` is the code of one network of the class on the points `0..n`: the atoms `l` of the
/// pairs `(i, j)` with `i < j`, from `i` to `j`, as the two bits `l - 1` each, in the order
/// `(0, 1), (0, 2), (1, 2), (0, 3), ...` of the columns, the first pair in the most significant
/// bits. For at most 6 points it is the least code of the class, and for 7 or 8 points the least
/// code among the orders of the points that an invariant of the points allows.
pub struct Dead {
    pub round: u32,
    pub n: usize,
    pub code: u64,
}

/// The network with a given code, see `Dead`.
pub fn decode(alg: &Algebra, n: usize, code: u64) -> Net {
    let mut conv = [0u8; 5];
    for (a, c) in conv.iter_mut().enumerate().take(alg.k.min(5)) {
        *c = alg.conv[a] as u8;
    }
    decode_with(&conv, n, code)
}

fn decode_with(conv: &[u8; 5], n: usize, mut code: u64) -> Net {
    let mut m: Net = [[0; 9]; 9];
    for j in (1..n).rev() {
        for i in (0..j).rev() {
            let l = (code & 3) as u8 + 1;
            code >>= 2;
            m[i][j] = l;
            m[j][i] = conv[l as usize];
        }
    }
    m
}

/// The code of the network on the points `p[0], p[1], ...` of `m`, in this order.
#[inline]
fn code_of(m: &Net, p: &[u8], n: usize) -> u64 {
    let mut c = 0u64;
    for j in 1..n {
        let col = p[j] as usize;
        for &pi in &p[..j] {
            c = (c << 2) | (m[pi as usize][col] - 1) as u64;
        }
    }
    c
}

const ID: [u8; 9] = [0, 1, 2, 3, 4, 5, 6, 7, 8];

#[inline]
fn get(bits: &[u64], c: u64) -> bool {
    bits[(c >> 6) as usize] >> (c & 63) & 1 == 1
}

#[inline]
fn set(bits: &mut [u64], c: u64) {
    bits[(c >> 6) as usize] |= 1 << (c & 63);
}

#[inline]
fn clear(bits: &mut [u64], c: u64) {
    bits[(c >> 6) as usize] &= !(1 << (c & 63));
}

#[inline]
fn mix(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51afd7ed558ccd);
    x ^= x >> 33;
    x = x.wrapping_mul(0xc4ceb9fe1a85ec53);
    x ^= x >> 33;
    x
}

/// All permutations of `0..n`.
fn permutations(n: usize) -> Vec<[u8; 8]> {
    let mut out = Vec::new();
    let mut p = [0, 1, 2, 3, 4, 5, 6, 7];
    let mut c = [0usize; 8];
    out.push(p);
    let mut i = 0;
    while i < n {
        if c[i] < i {
            p.swap(if i % 2 == 0 { 0 } else { c[i] }, i);
            out.push(p);
            c[i] += 1;
            i = 0;
        } else {
            c[i] = 0;
            i += 1;
        }
    }
    out
}

/// An invariant of every point of the network on the points `pts` of `w`, from two rounds of
/// refinement of the numbers of the atoms at a point.
fn invariants(n: usize, w: &Net, pts: &[u8]) -> [u64; 8] {
    let mut a = [0u64; 8];
    for v in 0..n {
        let mut c = 0u64;
        for u in 0..n {
            if u != v {
                c = c.wrapping_add(1u64 << (8 * (w[pts[v] as usize][pts[u] as usize] - 1)));
            }
        }
        a[v] = mix(c.wrapping_add(1));
    }
    let refine = |from: &[u64; 8]| {
        let mut to = [0u64; 8];
        for v in 0..n {
            let mut s = 0u64;
            for u in 0..n {
                if u != v {
                    let l = w[pts[v] as usize][pts[u] as usize] as u64;
                    s = s.wrapping_add(mix(from[u].wrapping_mul(5).wrapping_add(l)));
                }
            }
            to[v] = mix(from[v] ^ s.wrapping_mul(0x9E3779B97F4A7C15));
        }
        to
    };
    let inv = refine(&refine(&a));
    inv
}

/// The canonical code of the network on the points `pts` of `w`: the least code among the orders
/// of the points in which the invariants do not decrease.
fn canon(n: usize, w: &Net, pts: &[u8]) -> u64 {
    canon_last(n, w, pts).0
}

/// The canonical code, and the set of the points (as bits of their positions in `pts`) that come
/// last in some order of the points that gives it.
fn canon_last(n: usize, w: &Net, pts: &[u8]) -> (u64, u16) {
    struct Search<'a> {
        n: usize,
        w: &'a Net,
        pts: &'a [u8],
        inv: [u64; 8],
        ord: [usize; 8],
        used: [bool; 8],
        cur: [usize; 8],
        best: Option<u64>,
        last: u16,
    }
    fn rec(s: &mut Search, j: usize, code: u64) {
        if j == s.n {
            if s.best.map_or(true, |b| code < b) {
                s.best = Some(code);
                s.last = 0;
            }
            if s.best == Some(code) {
                s.last |= 1 << s.cur[s.n - 1];
            }
            return;
        }
        let first = (0..s.n).find(|&t| !s.used[s.ord[t]]).unwrap();
        let iv = s.inv[s.ord[first]];
        let rem: usize = (j + 1..s.n).sum();
        for t in first..s.n {
            let v = s.ord[t];
            if s.inv[v] != iv {
                break;
            }
            if s.used[v] {
                continue;
            }
            let mut cd = code;
            for i in 0..j {
                cd = (cd << 2) | (s.w[s.pts[s.cur[i]] as usize][s.pts[v] as usize] - 1) as u64;
            }
            if let Some(b) = s.best {
                if cd > b >> (2 * rem) {
                    continue;
                }
            }
            s.used[v] = true;
            s.cur[j] = v;
            rec(s, j + 1, cd);
            s.used[v] = false;
        }
    }
    let inv = invariants(n, w, pts);
    let mut ord = [0usize; 8];
    for (v, o) in ord.iter_mut().enumerate() {
        *o = v;
    }
    ord[..n].sort_by_key(|&v| inv[v]);
    let mut s = Search { n, w, pts, inv, ord, used: [false; 8], cur: [0; 8], best: None, last: 0 };
    rec(&mut s, 0, 0);
    (s.best.unwrap(), s.last)
}

/// The canonical code of a network on `n` points, which is the same for isomorphic networks.
pub fn canonical(n: usize, net: &Net) -> u64 {
    if n <= 1 {
        0
    } else {
        canon(n, net, &ID)
    }
}

/// The tables of the algebra, and those of a cheap fingerprint of the networks.
struct Tables {
    ok: [[[bool; 5]; 5]; 5],
    conv: [u8; 5],
    /// `tm[c][e]`: the atoms `l` from `k` to a new point `z`, as a mask, that the triangle
    /// `(p, k, z)` allows, where `c` is the atom from `p` to `k` and `e` the atom from `p` to `z`.
    tm: [[u8; 5]; 5],
    h1: Vec<u64>,
    h2: Vec<[u64; 4]>,
}

impl Tables {
    fn new(alg: &Algebra) -> Tables {
        let mut ok = [[[false; 5]; 5]; 5];
        let mut conv = [0u8; 5];
        for a in 0..5 {
            conv[a] = alg.conv[a] as u8;
            for b in 0..5 {
                for c in 0..5 {
                    ok[a][b][c] = alg.ok(a, b, c);
                }
            }
        }
        let mut tm = [[0u8; 5]; 5];
        for c in 1..5 {
            for e in 1..5 {
                for l in 1..5 {
                    if ok[c][l][e] {
                        tm[c][e] |= 1 << (l - 1);
                    }
                }
            }
        }
        let mut s = 0x1234567887654321u64;
        let (mut h1, mut h2) = (Vec::with_capacity(4096), Vec::with_capacity(4096));
        for _ in 0..4096 {
            s = mix(s.wrapping_add(0x9E3779B97F4A7C15));
            h1.push(s);
            let mut row = [0u64; 4];
            for r in row.iter_mut() {
                s = mix(s.wrapping_add(0x9E3779B97F4A7C15));
                *r = s;
            }
            h2.push(row);
        }
        Tables { ok, conv, tm, h1, h2 }
    }

    /// A fingerprint of the network on the points `pts` of `w`, the same for isomorphic networks.
    #[inline]
    fn fingerprint(&self, n: usize, w: &Net, pts: &[u8]) -> u64 {
        let mut cnt = [0usize; 8];
        for v in 0..n {
            let row = &w[pts[v] as usize];
            let mut c = 0usize;
            for u in 0..n {
                if u != v {
                    c += 1 << (3 * (row[pts[u] as usize] - 1));
                }
            }
            cnt[v] = c;
        }
        let mut fp = 0u64;
        for v in 0..n {
            let row = &w[pts[v] as usize];
            let mut s = self.h1[cnt[v]];
            for u in 0..n {
                if u != v {
                    s = s.wrapping_add(self.h2[cnt[u]][(row[pts[u] as usize] - 1) as usize]);
                }
            }
            fp = fp.wrapping_add((s ^ (s >> 29)).wrapping_mul(0xBF58476D1CE4E5B9));
        }
        fp ^ (fp >> 31)
    }
}

const FILTER_BITS: u64 = 1 << 27;

/// The dead classes of the sparse level: a set of codes, with a filter on their fingerprints.
struct DeadSet {
    table: Vec<u64>,
    count: usize,
    filter: Vec<u64>,
}

impl DeadSet {
    fn new() -> DeadSet {
        DeadSet { table: vec![0; 1 << 20], count: 0, filter: vec![0; (FILTER_BITS / 64) as usize] }
    }

    fn insert_raw(&mut self, k: u64) {
        let mask = self.table.len() as u64 - 1;
        let mut h = mix(k) & mask;
        while self.table[h as usize] != 0 {
            if self.table[h as usize] == k + 1 {
                return;
            }
            h = (h + 1) & mask;
        }
        self.table[h as usize] = k + 1;
        self.count += 1;
    }

    fn insert(&mut self, k: u64, fingerprint: u64) {
        if 2 * (self.count + 1) > self.table.len() {
            let old = std::mem::replace(&mut self.table, vec![0; 0]);
            self.table = vec![0; old.len() * 4];
            self.count = 0;
            for x in old {
                if x != 0 {
                    self.insert_raw(x - 1);
                }
            }
        }
        self.insert_raw(k);
        set(&mut self.filter, fingerprint & (FILTER_BITS - 1));
    }

    #[inline]
    fn has(&self, k: u64) -> bool {
        let mask = self.table.len() as u64 - 1;
        let mut h = mix(k) & mask;
        while self.table[h as usize] != 0 {
            if self.table[h as usize] == k + 1 {
                return true;
            }
            h = (h + 1) & mask;
        }
        false
    }

    #[inline]
    fn maybe(&self, fingerprint: u64) -> bool {
        get(&self.filter, fingerprint & (FILTER_BITS - 1))
    }
}

/// The state that all threads read while a level is checked.
struct Shared<'a> {
    t: &'a Tables,
    /// The top dense level.
    d: usize,
    /// The bit sets of the networks of the dense levels that are consistent and not known dead.
    alive: &'a [Vec<u64>],
    /// The dead classes of the sparse levels in play, on `d + 1`, `d + 2`, ... points.
    dead: Vec<&'a DeadSet>,
}

impl Shared<'_> {
    /// Whether the network on the points `0..n` of `m` contains a network on fewer points that is
    /// dead: one on `d` points that is not alive, or one of a sparse level below `n` that is dead.
    fn contains_dead(&self, m: &Net, n: usize) -> bool {
        (self.d..n).any(|c| {
            let mut found = false;
            subsets(n, c, |pts| {
                found = if c == self.d {
                    !get(&self.alive[self.d], code_of(m, pts, c))
                } else {
                    let set = self.dead[c - self.d - 1];
                    set.count != 0 && set.maybe(self.t.fingerprint(c, m, pts)) && set.has(canon(c, m, pts))
                };
                found
            });
            found
        })
    }
}

/// Calls `f` on the subsets of `c` points of `0..n`, as increasing lists, in lexicographic order,
/// until it returns `true`.
fn subsets(n: usize, c: usize, mut f: impl FnMut(&[u8]) -> bool) {
    let mut comb = [0u8; 9];
    for (i, x) in comb.iter_mut().enumerate().take(c) {
        *x = i as u8;
    }
    loop {
        if f(&comb[..c]) {
            return;
        }
        let Some(i) = (0..c).rev().find(|&i| comb[i] as usize != n - c + i) else { return };
        comb[i] += 1;
        for q in i + 1..c {
            comb[q] = comb[q - 1] + 1;
        }
    }
}

/// The work space of a thread for checking one network.
struct Work {
    n: usize,
    m: Net,
    /// The atoms from the points of the network to the new point.
    e: [u8; 8],
    /// The subsets of `d - 1` points, by their largest point, with the bits of the dense level
    /// `d` for the extensions of the network on each subset by a point.
    sub: Vec<[u8; 6]>,
    by_max: [Vec<usize>; 8],
    rows: Vec<[u64; 16]>,
    direct: bool,
    base: u64,
    /// The extensions that are alive as far as the dense levels can tell, as codes of the atoms
    /// from the points to the new point.
    leaf: Vec<u16>,
}

impl Work {
    fn new() -> Work {
        Work {
            n: 0,
            m: [[0; 9]; 9],
            e: [0; 8],
            sub: Vec::new(),
            by_max: Default::default(),
            rows: Vec::new(),
            direct: false,
            base: 0,
            leaf: Vec::with_capacity(1 << 14),
        }
    }

    fn dfs(&mut self, s: &Shared, k: usize, idx: u32) {
        let n = self.n;
        if k == n {
            if !self.direct || get(&s.alive[n + 1], self.base | idx as u64) {
                self.leaf.push(idx as u16);
            }
            return;
        }
        let size = s.d - 1;
        let mut allowed = 15u8;
        for p in 0..k {
            allowed &= s.t.tm[self.m[p][k] as usize][self.e[p] as usize];
        }
        for t in 0..self.by_max[k].len() {
            if allowed == 0 {
                break;
            }
            let x = self.by_max[k][t];
            let mut pre = 0u32;
            for q in 0..size - 1 {
                pre = (pre << 2) | (self.e[self.sub[x][q] as usize] - 1) as u32;
            }
            pre <<= 2;
            allowed &= (self.rows[x][(pre >> 6) as usize] >> (pre & 63)) as u8 & 15;
        }
        if k == n - 1 && !self.direct {
            for l in 0..4u32 {
                if allowed >> l & 1 == 1 {
                    self.leaf.push((idx << 2 | l) as u16);
                }
            }
            return;
        }
        for l in 1..=4u8 {
            if allowed >> (l - 1) & 1 == 1 {
                self.e[k] = l;
                self.dfs(s, k + 1, idx << 2 | (l - 1) as u32);
            }
        }
    }

    /// Lists the extensions of the network `self.m` on `n` points, with the code `code` when
    /// `n < d - 1`, all of whose subnetworks on at most `d` points are alive.
    fn leaves(&mut self, s: &Shared, n: usize, code: u64) {
        let size = s.d - 1;
        self.n = n;
        self.leaf.clear();
        self.sub.clear();
        self.rows.clear();
        for b in self.by_max.iter_mut() {
            b.clear();
        }
        if n >= size {
            self.direct = false;
            let mut comb = [0u8; 6];
            for (i, c) in comb.iter_mut().enumerate().take(size) {
                *c = i as u8;
            }
            let words = 1usize << (2 * size - 6);
            loop {
                let x = self.sub.len();
                self.sub.push(comb);
                self.by_max[comb[size - 1] as usize].push(x);
                let off = (code_of(&self.m, &comb, size) << (2 * size) >> 6) as usize;
                let mut row = [0u64; 16];
                row[..words].copy_from_slice(&s.alive[s.d][off..off + words]);
                self.rows.push(row);
                let Some(i) = (0..size).rev().find(|&i| comb[i] as usize != n - size + i) else { break };
                comb[i] += 1;
                for q in i + 1..size {
                    comb[q] = comb[q - 1] + 1;
                }
            }
        } else {
            self.direct = true;
            self.base = code << (2 * n);
        }
        self.dfs(s, 0, 0);
    }

    /// Whether the extension of `self.m` by `self.e` is dead by a dead class of a sparse level:
    /// whether one of its subnetworks that contain the new point is.
    fn found_dead(&mut self, s: &Shared, n: usize) -> bool {
        if s.dead.is_empty() || n < s.d {
            return false;
        }
        for k in 0..n {
            self.m[k][n] = self.e[k];
            self.m[n][k] = s.t.conv[self.e[k] as usize];
        }
        self.m[n][n] = 0;
        let top = s.d + s.dead.len();
        for c in (s.d + 1..=top.min(n + 1)).rev() {
            let set = s.dead[c - s.d - 1];
            if set.count == 0 {
                continue;
            }
            // the subnetworks on `c` points: `c - 1` old points and the new one
            let mut found = false;
            let m = &self.m;
            subsets(n, c - 1, |old| {
                let mut pts = [0u8; 9];
                pts[..c - 1].copy_from_slice(old);
                pts[c - 1] = n as u8;
                found = set.maybe(s.t.fingerprint(c, m, &pts)) && set.has(canon(c, m, &pts));
                found
            });
            if found {
                return true;
            }
        }
        false
    }

    /// Whether the network `self.m` on `n` points dies in this round: some cycle on one of its
    /// pairs, which none of its points witnesses, has no extension by a witness that is alive.
    fn check(&mut self, s: &Shared, n: usize, code: u64) -> bool {
        self.leaves(s, n, code);
        let ok = &s.t.ok;
        let conv = &s.t.conv;
        // the cycles to witness: `need1[i]` for the identity at `i`, by the atom to the witness,
        // and `need2[i][j]` for the pair `i < j`, by the atoms from `i` and from `j` to the witness
        let mut need1 = [0u32; 8];
        let mut cov1 = [0u32; 8];
        let mut need2 = [[0u32; 8]; 8];
        let mut cov2 = [[0u32; 8]; 8];
        let mut rem = 0u32;
        for i in 0..n {
            need1[i] = 15;
            for w in 0..n {
                if w != i {
                    need1[i] &= !(1 << (self.m[i][w] - 1));
                }
            }
            rem += need1[i].count_ones();
        }
        for i in 0..n {
            for j in i + 1..n {
                let mut nd = 0u32;
                for x in 1..=4u8 {
                    for y in 1..=4u8 {
                        if ok[x as usize][conv[y as usize] as usize][self.m[i][j] as usize]
                            && !(0..n).any(|w| w != i && w != j && self.m[i][w] == x && self.m[j][w] == y)
                        {
                            nd |= 1 << ((x - 1) * 4 + (y - 1));
                        }
                    }
                }
                need2[i][j] = nd;
                rem += nd.count_ones();
            }
        }
        // the extensions that witness many cycles are verified first, since a verification on the
        // sparse level is expensive
        let count = self.leaf.len();
        let step = if count % 7919 == 0 { 7907 } else { 7919 };
        for threshold in [8u32, 3, 1] {
            if rem == 0 {
                break;
            }
            for q in 0..count {
                if rem == 0 {
                    break;
                }
                let mut idx = self.leaf[q * step % count];
                for k in (0..n).rev() {
                    self.e[k] = (idx & 3) as u8 + 1;
                    idx >>= 2;
                }
                let mut useful = 0u32;
                for i in 0..n {
                    let a = self.e[i] - 1;
                    useful += (need1[i] & !cov1[i] & (1 << a) != 0) as u32;
                    for j in i + 1..n {
                        useful += (need2[i][j] & !cov2[i][j] & (1 << (a * 4 + self.e[j] - 1)) != 0) as u32;
                    }
                }
                if useful == 0 || (useful < threshold && useful < rem) || self.found_dead(s, n) {
                    continue;
                }
                for i in 0..n {
                    let a = self.e[i] - 1;
                    rem -= (need1[i] & !cov1[i] & (1 << a) != 0) as u32;
                    cov1[i] |= 1 << a;
                    for j in i + 1..n {
                        let b = 1 << (a * 4 + self.e[j] - 1);
                        rem -= (need2[i][j] & !cov2[i][j] & b != 0) as u32;
                        cov2[i][j] |= b;
                    }
                }
            }
        }
        rem != 0
    }
}

/// Runs `f` on the ranges of a split of `0..len` into pieces of `grain` items, on `threads`
/// threads with a work space each, and returns the work spaces.
fn parallel<T: Send>(
    threads: usize,
    len: usize,
    grain: usize,
    make: impl Fn() -> T + Sync,
    f: impl Fn(std::ops::Range<usize>, &mut T) + Sync,
) -> Vec<T> {
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads.max(1))
            .map(|_| {
                scope.spawn(|| {
                    let mut local = make();
                    loop {
                        let start = next.fetch_add(grain, Ordering::Relaxed);
                        if start >= len {
                            break;
                        }
                        f(start..(start + grain).min(len), &mut local);
                    }
                    local
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    })
}

/// The bit sets of the consistent networks on `1..=d` points.
fn consistent(t: &Tables, d: usize) -> Vec<Vec<u64>> {
    let mut alive: Vec<Vec<u64>> = vec![Vec::new(); d + 1];
    for (m, a) in alive.iter_mut().enumerate().skip(1) {
        *a = vec![0; (((1u64 << (m * (m - 1))) + 63) / 64) as usize + 1];
    }
    set(&mut alive[1], 0);
    for m in 2..=d {
        let (lower, upper) = alive.split_at_mut(m);
        let (prev, cur) = (&lower[m - 1], &mut upper[0]);
        for (w, &word) in prev.iter().enumerate() {
            let mut x = word;
            while x != 0 {
                let code = w as u64 * 64 + x.trailing_zeros() as u64;
                x &= x - 1;
                let net = decode_with(&t.conv, m - 1, code);
                let mut e = [0u8; 8];
                let mut k = 0usize;
                loop {
                    if k == m - 1 {
                        let idx = e[..m - 1].iter().fold(0u64, |i, &l| i << 2 | (l - 1) as u64);
                        set(cur, code << (2 * (m - 1)) | idx);
                    } else {
                        e[k] += 1;
                        if e[k] <= 4 {
                            if (0..k).all(|p| t.ok[net[p][k] as usize][e[k] as usize][e[p] as usize]) {
                                k += 1;
                                if k < m - 1 {
                                    e[k] = 0;
                                }
                            }
                            continue;
                        }
                    }
                    if k == 0 {
                        break;
                    }
                    k -= 1;
                }
            }
        }
    }
    alive
}

/// The least code of every isomorphism class of the networks of a bit set on `m` points.
fn representatives(t: &Tables, m: usize, alive: &[u64], perms: &[[u8; 8]]) -> Vec<u64> {
    let mut seen = vec![0u64; alive.len()];
    let mut reps = Vec::new();
    for w in 0..alive.len() {
        let mut x = alive[w] & !seen[w];
        while x != 0 {
            let code = w as u64 * 64 + x.trailing_zeros() as u64;
            let net = decode_with(&t.conv, m, code);
            for p in perms {
                set(&mut seen, code_of(&net, p, m));
            }
            reps.push(code);
            x = alive[w] & !seen[w];
        }
    }
    reps
}

/// Clears the networks on `m` points that contain a network on `m - 1` points that is not alive,
/// and returns whether there was one.
fn close(t: &Tables, threads: usize, m: usize, alive: &mut [Vec<u64>]) -> bool {
    let (lower, upper) = alive.split_at_mut(m);
    let (prev, cur) = (&lower[m - 1], &mut upper[0]);
    const PIECE: usize = 4096;
    let pieces = Mutex::new(cur.chunks_mut(PIECE).enumerate());
    let changed = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..threads.max(1) {
            scope.spawn(|| loop {
                let Some((piece, words)) = pieces.lock().unwrap().next() else { break };
                let mut any = false;
                for (w, word) in words.iter_mut().enumerate() {
                    let mut x = *word;
                    while x != 0 {
                        let b = x.trailing_zeros();
                        x &= x - 1;
                        let net = decode_with(&t.conv, m, ((piece * PIECE + w) as u64) * 64 + b as u64);
                        let dead = (0..m).any(|q| {
                            let mut pts = [0u8; 8];
                            let mut k = 0;
                            for y in 0..m {
                                if y != q {
                                    pts[k] = y as u8;
                                    k += 1;
                                }
                            }
                            !get(prev, code_of(&net, &pts, m - 1))
                        });
                        if dead {
                            *word &= !(1 << b);
                            any = true;
                        }
                    }
                }
                if any {
                    changed.store(1, Ordering::Relaxed);
                }
            });
        }
    });
    changed.load(Ordering::Relaxed) == 1
}

/// A sparse level: the classes, for each whether it is alive (0), contains a dead network (1),
/// or is dead by a cycle (2), and the set of the classes that are dead by a cycle.
struct Sparse {
    classes: Vec<u64>,
    status: Vec<u8>,
    dead: DeadSet,
}

/// Plays the game with `pebbles` pebbles (networks on at most `pebbles - 1` points; the levels
/// of 7 and 8 points are sparse, those of at most 6 points dense). Returns the dead classes in
/// the order found when the network on a single point dies, and `None` at a fixed point.
///
/// The algebra must have four diversity atoms, and `pebbles` must be between 5 and 9. Only the
/// classes that die by a cycle of their own are returned, not those that only contain a dead
/// network. The classes of a round are in the order of the levels from the top down, and those
/// of a level in the order of their codes.
///
/// With 9 pebbles the game with 8 pebbles is played first, to its fixed point, and the second
/// sparse level is then the list of the classes of networks on 8 points all of whose subnetworks
/// on 7 points survive it.
pub fn play(alg: &Algebra, pebbles: usize, threads: usize) -> Option<Vec<Dead>> {
    play_stats(alg, pebbles, threads).0
}

/// The game of `play`, with the numbers of classes on `0, 1, 2, ...` points that are alive at
/// the end (for a check against `slowgame.rs`).
pub fn play_stats(alg: &Algebra, pebbles: usize, threads: usize) -> (Option<Vec<Dead>>, Vec<usize>) {
    assert!(alg.k == 5, "the game is for algebras with four diversity atoms");
    assert!((5..=9).contains(&pebbles), "the game is for 5 to 9 pebbles");
    let (d, want_sparse) = if pebbles >= 8 { (6, pebbles - 7) } else { (pebbles - 1, 0) };
    let threads = threads.max(1);
    let t = Tables::new(alg);
    let perms: Vec<Vec<[u8; 8]>> = (0..=d).map(permutations).collect();
    let mut alive = consistent(&t, d);
    let reps: Vec<Vec<u64>> =
        (0..=d).map(|m| if m == 0 { Vec::new() } else { representatives(&t, m, &alive[m], &perms[m]) }).collect();
    let mut sparse: Vec<Sparse> = Vec::new();
    let mut found: Vec<Dead> = Vec::new();
    let mut round = 0u32;
    // `CERTGEN_PROGRESS` prints the deaths of every level of every round as the game goes
    let progress = std::env::var_os("CERTGEN_PROGRESS").is_some();
    // `CERTGEN_COUNT_TOP` stops when the top sparse level is listed, after printing its size;
    // `CERTGEN_SAMPLE=k` then lists it only from every k-th class below (an estimate)
    let count_top = std::env::var_os("CERTGEN_COUNT_TOP").is_some();
    let sample: usize = std::env::var("CERTGEN_SAMPLE").ok().and_then(|x| x.parse().ok()).unwrap_or(1);
    let start = std::time::Instant::now();
    loop {
        round += 1;
        let mut total = 0usize;
        let mut changed = [false; 8];
        let top = d + sparse.len();
        for level in (1..=top).rev() {
            // the indices of the classes of the level that die, and for a sparse level also
            // those that contain a dead network
            let mut dying: Vec<usize> = Vec::new();
            if level > d {
                let results = {
                    let shared = Shared { t: &t, d, alive: &alive, dead: sparse.iter().map(|x| &x.dead).collect() };
                    let sp = &sparse[level - d - 1];
                    let (classes, status) = (&sp.classes, &sp.status);
                    parallel(
                        threads,
                        classes.len(),
                        2048,
                        || (Work::new(), Vec::new(), Vec::new()),
                        |range, (work, dying, contained): &mut (Work, Vec<usize>, Vec<usize>)| {
                            for x in range {
                                if status[x] != 0 {
                                    continue;
                                }
                                let n = level;
                                work.m = decode_with(&t.conv, n, classes[x]);
                                if shared.contains_dead(&work.m, n) {
                                    contained.push(x);
                                } else if work.check(&shared, n, classes[x]) {
                                    dying.push(x);
                                }
                            }
                        },
                    )
                };
                let status = &mut sparse[level - d - 1].status;
                for (_, d1, contained) in results {
                    dying.extend(d1);
                    for x in contained {
                        status[x] = 1;
                    }
                }
            } else {
                let shared = Shared { t: &t, d, alive: &alive, dead: sparse.iter().map(|x| &x.dead).collect() };
                let level_reps = &reps[level];
                let results = parallel(
                    threads,
                    level_reps.len(),
                    64,
                    || (Work::new(), Vec::new()),
                    |range, (work, dying): &mut (Work, Vec<usize>)| {
                        for r in range {
                            let code = level_reps[r];
                            if !get(&shared.alive[level], code) {
                                continue;
                            }
                            work.m = decode_with(&t.conv, level, code);
                            if work.check(&shared, level, code) {
                                dying.push(r);
                            }
                        }
                    },
                );
                for (_, d1) in results {
                    dying.extend(d1);
                }
            }
            // apply the deaths of this level, in the order of the classes
            dying.sort_unstable();
            total += dying.len();
            if progress {
                let kind = if level > d { "sparse" } else { "dense" };
                eprintln!(
                    "game: round {round}, {level} points ({kind}): {} classes die, {:.0} s",
                    dying.len(),
                    start.elapsed().as_secs_f64()
                );
            }
            for &x in &dying {
                if level <= d {
                    let code = reps[level][x];
                    let net = decode_with(&t.conv, level, code);
                    for p in &perms[level] {
                        clear(&mut alive[level], code_of(&net, p, level));
                    }
                    changed[level] = true;
                    found.push(Dead { round, n: level, code });
                } else {
                    let sp = &mut sparse[level - d - 1];
                    let code = sp.classes[x];
                    sp.status[x] = 2;
                    let net = decode_with(&t.conv, level, code);
                    sp.dead.insert(code, t.fingerprint(level, &net, &ID));
                    found.push(Dead { round, n: level, code });
                }
            }
            // the networks of the dense levels above that contain a network that just died
            if level <= d && changed[level] {
                for m in level + 1..=d {
                    if changed[m - 1] && close(&t, threads, m, &mut alive) {
                        changed[m] = true;
                    }
                }
            }
        }
        if total == 0 {
            if sparse.len() < want_sparse {
                // a fixed point of the game on the levels so far: list the classes of the
                // networks on one more point all of whose subnetworks are alive
                let n = d + sparse.len();
                let codes = {
                    let shared = Shared { t: &t, d, alive: &alive, dead: sparse.iter().map(|x| &x.dead).collect() };
                    // the networks on `n` points that are alive, as codes
                    let below: Vec<u64> = match sparse.last() {
                        None => reps[d].iter().copied().filter(|&c| get(&alive[d], c)).collect(),
                        Some(sp) => (0..sp.classes.len()).filter(|&x| sp.status[x] == 0).map(|x| sp.classes[x]).collect(),
                    };
                    let below: Vec<u64> = if sparse.is_empty() { below } else { below.into_iter().step_by(sample).collect() };
                    let results = parallel(
                        threads,
                        below.len(),
                        64,
                        || (Work::new(), Vec::new()),
                        |range, (work, codes): &mut (Work, Vec<u64>)| {
                            for r in range {
                                let code = below[r];
                                work.m = decode_with(&t.conv, n, code);
                                work.leaves(&shared, n, code);
                                for q in 0..work.leaf.len() {
                                    let mut idx = work.leaf[q];
                                    for k in (0..n).rev() {
                                        work.e[k] = (idx & 3) as u8 + 1;
                                        idx >>= 2;
                                    }
                                    if n == d {
                                        for k in 0..n {
                                            work.m[k][n] = work.e[k];
                                            work.m[n][k] = t.conv[work.e[k] as usize];
                                        }
                                        work.m[n][n] = 0;
                                        codes.push(canon(n + 1, &work.m, &ID));
                                    } else if !work.found_dead(&shared, n) {
                                        // every class is listed from its networks in which the
                                        // new point can come last in a canonical order
                                        let (c, last) = canon_last(n + 1, &work.m, &ID);
                                        if last >> n & 1 == 1 {
                                            codes.push(c);
                                        }
                                    }
                                }
                            }
                        },
                    );
                    let mut codes: Vec<u64> = Vec::with_capacity(results.iter().map(|r| r.1.len()).sum());
                    for (_, c) in results {
                        codes.extend_from_slice(&c);
                    }
                    codes
                };
                let mut classes = codes;
                classes.sort_unstable();
                classes.dedup();
                classes.shrink_to_fit();
                if progress || count_top {
                    eprintln!("game: {} classes on {} points, {:.0} s", classes.len(), n + 1, start.elapsed().as_secs_f64());
                }
                let status = vec![0; classes.len()];
                sparse.push(Sparse { classes, status, dead: DeadSet::new() });
                if count_top && sparse.len() == want_sparse {
                    return (None, Vec::new());
                }
                round -= 1;
                continue;
            }
            let mut counts: Vec<usize> = (0..=d).map(|m| reps[m].iter().filter(|&&c| get(&alive[m], c)).count()).collect();
            counts.extend(sparse.iter().map(|sp| sp.status.iter().filter(|&&x| x == 0).count()));
            return (None, counts);
        }
        if !get(&alive[1], 0) {
            return (Some(found), Vec::new());
        }
    }
}
