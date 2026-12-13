//! Follow the deletion timestamps back to individual challenges. A
//! transfer requiring two new witnesses becomes a step plus an ordinary
//! subproof for each reply. Pure changes of anchor only compose maps.
use super::frames::*;
use super::ordinary::*;
use std::collections::HashMap;
const ID: Map = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Claim {
    k: usize,
    p: u16,
    q: u16,
    h: u8,
}
impl Claim {
    fn root(k: usize) -> Self {
        Self {
            k,
            p: ABSENT,
            q: ABSENT,
            h: 0,
        }
    }
    fn n(self) -> usize {
        8 + (self.p != ABSENT) as usize + (self.q != ABSENT) as usize
    }
    fn rank(self, f: &Frame) -> u32 {
        if self.p == ABSENT {
            f.root
        } else if self.q == ABSENT {
            f.unary[self.p as usize]
        } else {
            f.edge(self.p as usize, self.q as usize, self.h)
        }
    }
    fn board(self, f: &Frame) -> Board {
        if self.q != ABSENT {
            return f.pair(self.p as usize, self.q as usize, self.h);
        }
        let mut g = f.base;
        if self.p != ABSENT {
            g.append(&f.rows[self.p as usize])
        }
        g
    }
}
#[derive(Clone, Copy, Debug)]
struct Link {
    claim: Claim,
    ord: Map,
    price: u32,
}
enum Proof {
    Existing(Link),
    Ask(Demand, Vec<(Map, Proof)>),
}
impl Proof {
    fn cost(&self) -> u32 {
        match self {
            Self::Existing(r) => r.price,
            Self::Ask(_, children) => 64 + children.iter().map(|(_, t)| t.cost()).sum::<u32>(),
        }
    }
}
// Given an already identified six-point embedding, its orientation
// and the last thirteen labels determine the full anchor.
fn token(g: &Board, ord: &Map) -> u32 {
    let mut k = (g.labels[ord[0] as usize][ord[5] as usize] - 3) as u32;
    for j in 6..8 {
        for i in 0..j {
            k = k * 4 + (g.labels[ord[i] as usize][ord[j] as usize] - 1) as u32
        }
    }
    k
}
fn identity(id: usize, n: usize) -> Ref {
    Ref { id, n, map: ID }
}
fn applied(mut r: Ref, ord: &Map) -> Ref {
    for j in 0..r.n {
        r.map[j] = ord[r.map[j] as usize]
    }
    r
}

pub struct Extract<'a, S> {
    lib: &'a mut Library,
    frames: &'a [Frame],
    bykey: HashMap<u32, usize>,
    prior: usize,
    frontier: usize,
    saved: HashMap<Claim, Ref>,
    push: S,
}
impl<'a, S: FnMut(&Board, Option<Demand>, &[Ref]) -> usize> Extract<'a, S> {
    pub fn new(
        lib: &'a mut Library,
        frames: &'a [Frame],
        prior: usize,
        frontier: usize,
        push: S,
    ) -> Self {
        let bykey = frames
            .iter()
            .enumerate()
            .map(|(i, f)| (token(&f.base, &ID), i))
            .collect();
        Self {
            lib,
            frames,
            bykey,
            prior,
            frontier,
            saved: HashMap::new(),
            push,
        }
    }
    // Already emitted claims can be reused regardless of deletion time.
    // Otherwise require a strictly earlier deletion.
    fn preference(&self, c: Claim, bound: u32) -> Option<u32> {
        let rank = c.rank(&self.frames[c.k]);
        assert_ne!(rank, 0);
        if rank == LIVE {
            return None;
        }
        if self.saved.contains_key(&c) {
            return Some(1);
        }
        if rank >= bound {
            return None;
        }
        Some(if rank == 1 {
            3
        } else {
            10 * (c.n() as u32 - 7) + rank.ilog2()
        })
    }
    // Choose a prior loss inside the current frame plus up to four extra vertices.
    fn inside(&self, g: &Board, k: usize, ord: &Map, bound: u32) -> Option<Link> {
        let f = &self.frames[k];
        let root = Claim::root(k);
        let mut best = None;
        let mut cost = u32::MAX;
        if let Some(price) = self.preference(root, bound) {
            return Some(Link {
                claim: root,
                ord: *ord,
                price,
            });
        }
        let mut mask = (1 << g.n) - 1;
        for &i in &ord[..8] {
            mask ^= 1 << i
        }
        let mut ps = [0u16; N];
        for i in Bits(mask) {
            let p = f.projected(g, ord, i) as u16;
            ps[i] = p;
            let c = Claim { p, ..root };
            if let Some(price) = self.preference(c, bound) {
                if price < cost {
                    cost = price;
                    let mut o = *ord;
                    o[8] = i as u8;
                    best = Some(Link {
                        claim: c,
                        ord: o,
                        price,
                    });
                }
            }
        }
        if cost == 1 {
            return best;
        }
        for i in Bits(mask) {
            for j in Bits(mask & ((1 << i) - 1)) {
                let h = g.labels[i][j];
                let (u, v) = if ps[i] < ps[j] || (ps[i] == ps[j] && h == 4) {
                    (j, i)
                } else {
                    (i, j)
                };
                let c = Claim {
                    p: ps[u],
                    q: ps[v],
                    h: g.labels[u][v],
                    ..root
                };
                if let Some(price) = self.preference(c, bound) {
                    if price < cost {
                        cost = price;
                        let mut o = *ord;
                        o[8] = u as u8;
                        o[9] = v as u8;
                        best = Some(Link {
                            claim: c,
                            ord: o,
                            price,
                        });
                    }
                }
            }
        }
        best
    }
    // Complete one or two missing demands, trying every consistent
    // new vertex. The price cap only prunes worse alternatives.
    fn attach(
        &self,
        g: &Board,
        ord: Map,
        missing: &[(usize, Demand)],
        bound: u32,
        cap: u32,
    ) -> Option<Proof> {
        if let Some((&(pos, d), rest)) = missing.split_first() {
            let rows = g.rows(Some(d));
            let mut cost = 64u32;
            if cap <= cost + rows.len() as u32 {
                return None;
            }
            let mut children = vec![];
            let mut o = ord;
            o[pos] = g.n as u8;
            for row in rows {
                let mut b = *g;
                b.append(&row);
                let sub = self.attach(&b, o, rest, bound, cap - cost)?;
                cost += sub.cost();
                if cost >= cap {
                    return None;
                }
                children.push((row, sub));
            }
            Some(Proof::Ask(d, children))
        } else {
            let k = self.bykey[&token(g, &ord)];
            let link = self.inside(g, k, &ord, bound)?;
            (link.price < cap).then_some(Proof::Existing(link))
        }
    }
    fn transfer(&self, g: &Board, bound: u32) -> Option<Proof> {
        let mut cap = u32::MAX;
        let mut best = None;
        cycles(g, |mut ord| {
            let (x, y) = (ord[4] as usize, ord[5] as usize);
            let z = g.labels[ord[0] as usize][y];
            let demands: [Demand; 3] = std::array::from_fn(|i| role(i, x, y, z));
            let choices = demands.map(|d| {
                let mut set = 0u16;
                for i in 0..g.n {
                    if g.labels[x][i] == d.a && g.labels[y][i] == d.b {
                        set |= 1 << i
                    }
                }
                if set == 0 {
                    1 << N
                } else {
                    set
                }
            });
            for (u, v) in CHOICES {
                for a in Bits(choices[u]) {
                    for b in Bits(choices[v]) {
                        let mut moves = [(6, demands[u]), (7, demands[v])];
                        let mut n = 0;
                        if a < N {
                            ord[6] = a as u8
                        } else {
                            moves[n] = (6, demands[u]);
                            n += 1
                        }
                        if b < N {
                            ord[7] = b as u8
                        } else {
                            moves[n] = (7, demands[v]);
                            n += 1
                        }
                        if n > 0 && cap <= 64 {
                            continue;
                        }
                        for s in 0..if n == 2 { 2 } else { 1 } {
                            if s == 1 {
                                moves.swap(0, 1)
                            }
                            if let Some(plan) = self.attach(g, ord, &moves[..n], bound, cap) {
                                cap = plan.cost();
                                best = Some(plan);
                                if cap == 1 {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
            false
        });
        best
    }
    // Reconstruct the live masks at the moment this position died.
    // Every failing demand is an alternative proof of the same claim.
    fn local(&self, c: Claim, g: &Board, bound: u32) -> Option<Proof> {
        let f = &self.frames[c.k];
        let n = f.rows.len();
        let mut failed = Vec::new();
        let allowed = |p: usize| {
            let mut out = [Set::EMPTY; 5];
            for t in 0..n {
                for h in 1..=4 {
                    if f.edge(p, t, h) >= bound {
                        out[h as usize].insert(t)
                    }
                }
            }
            out
        };
        if c.q != ABSENT {
            let p = c.p as usize;
            let q = c.q as usize;
            f.uncovered(p, q, c.h, &allowed(p), &allowed(q), |d| {
                failed.push(d);
                false
            });
        } else if c.p != ABSENT {
            let p = c.p as usize;
            let s = allowed(p);
            for &d in &f.around[p] {
                if !s[d.b as usize].intersects(&f.cols[d.i][d.a as usize]) {
                    failed.push(d)
                }
            }
        } else {
            let mut active = Set::EMPTY;
            for p in 0..n {
                if f.unary[p] >= bound {
                    active.insert(p)
                }
            }
            for &(d, opts) in &f.asks {
                if !opts.intersects(&active) {
                    failed.push(d)
                }
            }
        }
        let mut best = None;
        let mut cap = u32::MAX;
        'trial: for d in failed {
            let mut cost = 64;
            let rows = g.rows(Some(d));
            if cost + rows.len() as u32 >= cap {
                continue;
            }
            let mut children = Vec::new();
            for row in rows {
                let mut b = *g;
                b.append(&row);
                let Some(link) = self.inside(&b, c.k, &ID, bound) else {
                    continue 'trial;
                };
                cost += link.price;
                if cost >= cap {
                    continue 'trial;
                }
                children.push((row, Proof::Existing(link)));
            }
            cap = cost;
            best = Some(Proof::Ask(d, children));
        }
        best
    }
    fn finish(&mut self, g: &Board, plan: Proof) -> Ref {
        match plan {
            Proof::Existing(link) => applied(self.prove(link.claim), &link.ord),
            Proof::Ask(d, children) => {
                let mut deps = Vec::new();
                for (row, proof) in children {
                    let mut b = *g;
                    b.append(&row);
                    let r = self.finish(&b, proof);
                    deps.push(r);
                }

                identity((self.push)(g, Some(d), &deps), g.n)
            }
        }
    }
    fn prove(&mut self, c: Claim) -> Ref {
        if let Some(r) = self.saved.get(&c) {
            return *r;
        }
        let f = &self.frames[c.k];
        let bound = c.rank(f);
        assert!(0 < bound && bound < LIVE);
        let g = c.board(f);
        let r = if bound == 1 {
            let mut r = self
                .lib
                .hit(&g, self.prior, (1 << 8) | (1 << 9))
                .unwrap_or_else(|| panic!("prior missing {}", g.code()));
            r.id = self.ordinary(r.id);

            r
        } else {
            let plan = if bound % STEP == 0 {
                self.transfer(&g, bound)
            } else {
                self.local(c, &g, bound)
            };
            let Some(plan) = plan else {
                panic!("uncovered {c:?} {} @ {bound}", g.code())
            };
            self.finish(&g, plan)
        };
        self.saved.insert(c, r);
        r
    }
    // The first ordinary game precedes the anchors. The eight shared
    // positions are proved by transfer. The concluding ordinary game
    // may use both of these earlier parts.
    pub fn ordinary(&mut self, id: usize) -> usize {
        if let Some(i) = self.lib.saved(id) {
            return i;
        }
        let g = self.lib.board(id);
        let line = if self.prior <= id && id < self.frontier {
            let plan = self
                .transfer(&g, LIVE)
                .unwrap_or_else(|| panic!("missing transfer {}", g.code()));
            let r = self.finish(&g, plan);
            if r.n == g.n && r.map[..r.n] == ID[..r.n] {
                r.id
            } else {
                (self.push)(&g, None, &[r])
            }
        } else {
            let (d, mut refs) = self.lib.plan(id);
            for r in &mut refs {
                r.id = self.ordinary(r.id)
            }

            (self.push)(&g, Some(d), &refs)
        };
        self.lib.mark(id, line);
        line
    }
}
