//! Certificates of representability by rules that keep a class of four-point networks, which
//! `Solution/Theory/Quads.lean` checks.
//!
//! A representation is built one point at a time: a cycle `(a, b)` on a pair `(x, y)` labelled
//! `c` without a witness gets a new point, whose atom to an old point is given by the atoms `p`
//! and `q` from `x` and `y` to it, and every four points of the networks form an *admitted
//! quartet*. The certificate (`Cert::Quads`) has these fields:
//!
//! * `description`: the construction in words.
//! * `quartets`: the admitted quartets of four distinct points up to a relabelling of the points,
//!   as strings of the six atoms `xy xz yz xw yw zw` of four points `x, y, z, w` (digits). The
//!   quartets with repeated points are those of the networks of at most three points whose
//!   triangles are cycles.
//! * `rules`: for every cycle `(a, b, c)` of diversity atoms, a string `cab` followed by the
//!   `k * k` atoms `r(p * k + q)` from the new point to an old point with the atoms `p` and `q`
//!   from the two ends (`0` where the pair `(p, q)` does not occur).
//!
//! `check` decides the conditions of `IntegralAtom.representable_of_quads` exactly as
//! `Quads.Data.checkAge`, `checkRule` and `checkCover` do. `search` finds certificates with a SAT
//! solver; it is the search of another agent (codex-directed's `quadpatch`, its default mode) on
//! the atoms of the algebra: the admitted quartets and the rules are variables, and the
//! conditions on the new point and up to three old points besides `x` and `y` are added as
//! clauses whenever a solution violates them.

use crate::catalog::{Algebra, Cert};
use std::collections::{BTreeMap, BTreeSet};
use varisat::ExtendFormula;

/// The six edges of four points, in the order `xy xz yz xw yw zw`.
const EDGES: [(usize, usize); 6] = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)];

/// A certificate in numbers.
pub struct Data {
    k: usize,
    /// `age[((xy * k + xz) * k + xw) * k^3 + (yz * k + yw) * k + zw]`.
    pub age: Vec<bool>,
    /// The rules: the cycle `(c, a, b)` and the row.
    pub rules: Vec<([usize; 3], Vec<usize>)>,
}

fn digits(s: &str) -> Option<Vec<usize>> {
    s.chars().map(|c| c.to_digit(36).map(|d| d as usize)).collect()
}

/// The index of a quartet in `Data::age`.
fn index(k: usize, q: [usize; 6]) -> usize {
    let [xy, xz, yz, xw, yw, zw] = q;
    (((xy * k + xz) * k + xw) * k * k * k) + ((yz * k + yw) * k + zw)
}

/// The quartets of all relabellings of the four points of a quartet.
fn relabellings(alg: &Algebra, q: [usize; 6]) -> Vec<[usize; 6]> {
    let mut t = [[0; 4]; 4];
    for (j, &(u, v)) in EDGES.iter().enumerate() {
        t[u][v] = q[j];
        t[v][u] = alg.conv[q[j]];
    }
    let mut out = Vec::new();
    for x in 0..4 {
        for y in 0..4 {
            for z in 0..4 {
                if x == y || x == z || y == z {
                    continue;
                }
                let p = [x, y, z, 6 - x - y - z];
                out.push(EDGES.map(|(u, v)| t[p[u]][p[v]]));
            }
        }
    }
    out
}

/// The certificate in numbers, if it is well formed.
pub fn data(alg: &Algebra, cert: &Cert) -> Option<Data> {
    let Cert::Quads { quartets, rules, .. } = cert else { return None };
    let k = alg.k;
    let mut age = vec![false; k.pow(6)];
    for q in quartets {
        let d = digits(q)?;
        if d.len() != 6 || d.iter().any(|&x| x >= k) {
            return None;
        }
        for r in relabellings(alg, [d[0], d[1], d[2], d[3], d[4], d[5]]) {
            age[index(k, r)] = true;
        }
    }
    // the quartets with repeated points: every map of the four points onto a network of at most
    // three points whose triangles are cycles
    for (a, b, c) in alg.triples() {
        // the points 0, 1, 2 with the atoms a from 0 to 1, b from 1 to 2 and c from 0 to 2
        let t = [[0, a, c], [alg.conv[a], 0, b], [alg.conv[c], alg.conv[b], 0]];
        for m in 0..81 {
            let p = [m % 3, m / 3 % 3, m / 9 % 3, m / 27];
            if p[0] != p[1] && p[0] != p[2] && p[0] != p[3] && p[1] != p[2] && p[1] != p[3] && p[2] != p[3] {
                continue;
            }
            age[index(k, EDGES.map(|(u, v)| t[p[u]][p[v]]))] = true;
        }
    }
    let mut out = Vec::new();
    for r in rules {
        let d = digits(r)?;
        if d.len() != 3 + k * k {
            return None;
        }
        out.push(([d[0], d[1], d[2]], d[3..].to_vec()));
    }
    Some(Data { k, age, rules: out })
}

impl Data {
    fn good(&self, q: [usize; 6]) -> bool {
        q.iter().all(|&x| x < self.k) && self.age[index(self.k, q)]
    }

    /// `Quads.Data.checkAge`.
    pub fn check_age(&self, alg: &Algebra) -> bool {
        let k = self.k;
        let all = |f: &dyn Fn(usize) -> bool| (0..k).all(f);
        let cv = &alg.conv;
        all(&|a| {
            all(&|b| {
                all(&|d| {
                    all(&|c| {
                        all(&|e| {
                            all(&|f| {
                                !self.good([a, b, d, c, e, f])
                                    || (alg.ok(a, d, b) && self.good([d, e, f, cv[a], cv[b], cv[c]]))
                            })
                        })
                    })
                })
            })
        }) && all(&|a| {
            all(&|d| {
                all(&|b| {
                    !alg.ok(a, d, b) || (self.good([0, a, a, b, b, d]) && self.good([a, 0, cv[a], b, d, b]))
                })
            })
        }) && all(&|a| self.good([0, 0, 0, a, a, a]))
    }

    /// `Quads.Data.checkRule`: the rule number `i` keeps the admitted quartets.
    pub fn check_rule(&self, alg: &Algebra, i: usize) -> bool {
        let k = self.k;
        let ([c, a, b], row) = &self.rules[i];
        let (c, a, b) = (*c, *a, *b);
        let cv = &alg.conv;
        let r = |p: usize, q: usize| row[p * k + q];
        let used = |p: usize, q: usize| p < k && q < k && self.good([c, p, q, p, q, 0]) && !(p == a && cv[q] == b);
        let ok = c < k
            && 0 < a
            && a < k
            && 0 < b
            && b < k
            && r(0, cv[c]) < k
            && cv[r(0, cv[c])] == a
            && r(c, 0) == b
            && (0..k).all(|p| (0..k).all(|q| !used(p, q) || (r(p, q) < k && r(p, q) != 0)));
        if !ok {
            return false;
        }
        let used_pairs: Vec<(usize, usize)> =
            (0..k).flat_map(|p| (0..k).map(move |q| (p, q))).filter(|&(p, q)| used(p, q)).collect();
        used_pairs.iter().all(|&(p1, q1)| {
            used_pairs.iter().all(|&(p2, q2)| {
                used_pairs.iter().all(|&(p3, q3)| {
                    (0..k).all(|d| {
                        (0..k).all(|e| {
                            (0..k).all(|f| {
                                !(self.good([c, p1, q1, p2, q2, d])
                                    && self.good([c, p1, q1, p3, q3, e])
                                    && self.good([c, p2, q2, p3, q3, f])
                                    && self.good([p1, p2, d, p3, e, f])
                                    && self.good([q1, q2, d, q3, e, f]))
                                    || self.good([r(p1, q1), r(p2, q2), d, r(p3, q3), e, f])
                            })
                        })
                    })
                })
            })
        })
    }

    /// `Quads.Data.checkCover`: every cycle of diversity atoms has a rule.
    pub fn check_cover(&self, alg: &Algebra) -> bool {
        let k = self.k;
        let keys: BTreeSet<[usize; 3]> = self.rules.iter().map(|(key, _)| *key).collect();
        (0..k).all(|c| (1..k).all(|a| (1..k).all(|b| !alg.ok(a, b, c) || keys.contains(&[c, a, b]))))
    }
}

/// Whether the certificate passes the checks of `IntegralAtom.representable_of_quads`.
pub fn check(alg: &Algebra, cert: &Cert) -> bool {
    let Some(d) = data(alg, cert) else { return false };
    d.check_age(alg) && (0..d.rules.len()).all(|i| d.check_rule(alg, i)) && d.check_cover(alg)
}

// -------------------------------------------------------------------------------------------
// The search

type V = i32;
const YES: V = 1;
const NO: V = -1;
/// The six points: `x`, `y` (when `c ≠ 0`) and up to four old points.
type Net = [[usize; 6]; 6];
const MAX: usize = 9;

struct Sat {
    solver: varisat::Solver<'static>,
    vars: usize,
}

impl Sat {
    fn new() -> Sat {
        let mut s = Sat { solver: varisat::Solver::new(), vars: 0 };
        assert_eq!(s.var(), YES);
        s.solver.add_clause(&[varisat::Lit::from_dimacs(1)]);
        s
    }
    fn var(&mut self) -> V {
        let v = self.solver.new_var();
        self.vars += 1;
        v.to_dimacs() as V
    }
    fn clause(&mut self, vs: &[V]) {
        if vs.contains(&YES) {
            return;
        }
        let lits: Vec<varisat::Lit> =
            vs.iter().filter(|&&v| v != NO).map(|&v| varisat::Lit::from_dimacs(v as isize)).collect();
        self.solver.add_clause(&lits);
    }
    fn solve(&mut self) -> Option<Vec<bool>> {
        if !self.solver.solve().expect("SAT solver failed") {
            return None;
        }
        let mut out = vec![false; self.vars + 1];
        for v in self.solver.model().unwrap() {
            out[v.var().index() + 1] = v.is_positive();
        }
        Some(out)
    }
}

fn value(model: &[bool], v: V) -> bool {
    model[v.unsigned_abs() as usize] == (v > 0)
}

/// The quartets of an algebra up to relabelling, with their variables.
struct Types {
    k: usize,
    /// The type of the quartet with the labels `key` (base `k - 1`, labels from `1`).
    id: Vec<usize>,
    quads: Vec<[usize; 6]>,
}

impl Types {
    fn new(alg: &Algebra) -> Types {
        let k = alg.k;
        let mut s = Types { k, id: vec![usize::MAX; (k - 1).pow(6)], quads: vec![] };
        for key in 0..s.id.len() {
            if s.id[key] != usize::MAX {
                continue;
            }
            let mut t = [[0; 4]; 4];
            let mut color = [0; 6];
            for (j, &(u, v)) in EDGES.iter().enumerate() {
                let a = 1 + key / (k - 1).pow(j as u32) % (k - 1);
                t[u][v] = a;
                t[v][u] = alg.conv[a];
                color[j] = a;
            }
            if (0..4).any(|x| (x + 1..4).any(|y| (y + 1..4).any(|z| !alg.ok(t[x][y], t[y][z], t[x][z])))) {
                continue;
            }
            let id = s.quads.len();
            s.quads.push(color);
            for x in 0..4 {
                for y in 0..4 {
                    for z in 0..4 {
                        if x != y && x != z && y != z {
                            let p = [x, y, z, 6 - x - y - z];
                            let key = s.key(|a, b| t[p[a]][p[b]]);
                            s.id[key] = id;
                        }
                    }
                }
            }
        }
        s
    }
    fn key(&self, f: impl Fn(usize, usize) -> usize) -> usize {
        EDGES.iter().enumerate().map(|(i, &(a, b))| (f(a, b) - 1) * (self.k - 1).pow(i as u32)).sum()
    }
}

/// A rule as SAT variables: `row[p * MAX + q][h]` for the atom `h` to an old point `(p, q)`.
struct RuleVars {
    g: (usize, usize, usize),
    row: Vec<[V; MAX]>,
}

fn profile(p: usize, q: usize) -> usize {
    p * MAX + q
}

impl RuleVars {
    fn new(g: (usize, usize, usize), alg: &Algebra, sat: &mut Sat) -> RuleVars {
        let k = alg.k;
        let (c, a, b) = g;
        let mut row = vec![[NO; MAX]; MAX * MAX];
        for p in 0..k {
            for q in 0..k {
                if !alg.ok(c, q, p) || (a == p && b == alg.conv[q]) {
                    continue;
                }
                let allowed: Vec<usize> =
                    (1..k).filter(|&h| alg.ok(a, h, p) && alg.ok(alg.conv[b], h, q)).collect();
                let r = &mut row[profile(p, q)];
                let mut opts: Vec<V> = vec![];
                for &h in &allowed {
                    r[h] = if allowed.len() == 1 { YES } else { sat.var() };
                    for &v in &opts {
                        sat.clause(&[-r[h], -v]);
                    }
                    opts.push(r[h]);
                }
                sat.clause(&opts);
            }
        }
        RuleVars { g, row }
    }
}

/// The check of one rule in a solution: networks of the anchors and up to three old points.
struct Check<'a> {
    alg: &'a Algebra,
    types: &'a Types,
    r: &'a RuleVars,
    vars: &'a [V],
    model: &'a [bool],
    picked: &'a [usize],
    t: Net,
    prof: [usize; 6],
    references: Vec<V>,
    cuts: BTreeSet<Vec<V>>,
    anchor: usize,
}

const LIMIT: usize = 96;
const MAX_OLD: usize = 5;

impl Check<'_> {
    fn reject(&mut self, ids: &[usize], result: Option<V>) {
        let mut cl: Vec<V> = self.references.iter().map(|&v| -v).collect();
        for &i in ids {
            let p = self.prof[i];
            let v = self.r.row[p][self.picked[p]];
            if v != YES {
                cl.push(-v);
            }
        }
        if let Some(j) = result {
            cl.push(j);
        }
        cl.sort_unstable();
        cl.dedup();
        self.cuts.insert(cl);
    }

    fn visit(&mut self, n: usize) {
        let start = self.anchor;
        let covers = |ids: &[usize]| (start..n).all(|j| ids.contains(&j));
        for i in 0..n {
            for j in i + 1..n {
                if covers(&[i, j]) && !self.alg.ok(self.picked[self.prof[i]], self.t[i][j], self.picked[self.prof[j]])
                {
                    self.reject(&[i, j], None);
                }
            }
        }
        for i in 0..n {
            for j in i + 1..n {
                for l in j + 1..n {
                    let ids = [i, j, l];
                    if !covers(&ids) {
                        continue;
                    }
                    let key = self.types.key(|a, b| {
                        if a == 0 { self.picked[self.prof[ids[b - 1]]] } else { self.t[ids[a - 1]][ids[b - 1]] }
                    });
                    let out = self.types.id[key];
                    if out != usize::MAX && !value(self.model, self.vars[out]) {
                        self.reject(&ids, Some(self.vars[out]));
                    }
                }
            }
        }
        if n < MAX_OLD.min(self.anchor + 3) && self.cuts.len() < LIMIT {
            self.add(n, 0);
        }
    }

    fn add(&mut self, n: usize, j: usize) {
        if self.cuts.len() >= LIMIT {
            return;
        }
        let k = self.alg.k;
        if j < n {
            for a in 1..k {
                if (0..j).any(|i| !self.alg.ok(self.t[i][j], a, self.t[i][n])) {
                    continue;
                }
                self.t[j][n] = a;
                self.t[n][j] = self.alg.conv[a];
                self.add(n, j + 1);
            }
            return;
        }
        let (c, a, b) = self.r.g;
        let q = if c == 0 { self.t[0][n] } else { self.t[1][n] };
        if self.t[0][n] == a && self.alg.conv[q] == b {
            return;
        }
        self.prof[n] = profile(self.t[0][n], q);
        let old = self.references.len();
        for i in 0..n {
            for j in i + 1..n {
                for l in j + 1..n {
                    let t = [i, j, l, n];
                    let key = self.types.key(|u, v| self.t[t[u]][t[v]]);
                    let v = self.vars[self.types.id[key]];
                    if !value(self.model, v) {
                        self.references.truncate(old);
                        return;
                    }
                    self.references.push(v);
                }
            }
        }
        self.visit(n + 1);
        self.references.truncate(old);
    }
}

/// A certificate found with a SAT solver for an algebra whose atoms are its own fine atoms, or
/// `None` when the problem becomes unsatisfiable or `rounds` rounds have passed.
pub fn search(alg: &Algebra, rounds: usize) -> Option<Cert> {
    let k = alg.k;
    if k > MAX {
        return None;
    }
    let types = Types::new(alg);
    let mut sat = Sat::new();
    let vars: Vec<V> = types.quads.iter().map(|_| sat.var()).collect();
    let mut rules = vec![];
    for c in 0..k {
        for a in 1..k {
            for b in 1..k {
                if alg.ok(a, b, c) && (c, a, b) <= (alg.conv[c], alg.conv[b], alg.conv[a]) {
                    rules.push(RuleVars::new((c, a, b), alg, &mut sat));
                }
            }
        }
    }
    for _ in 0..rounds {
        let m = sat.solve()?;
        let mut cuts = BTreeSet::new();
        let mut rows = BTreeMap::new();
        for r in &rules {
            let picked: Vec<usize> =
                r.row.iter().map(|row| (1..k).find(|&v| value(&m, row[v])).unwrap_or(0)).collect();
            let (c, _, _) = r.g;
            let anchor = if c == 0 { 1 } else { 2 };
            let mut check = Check {
                alg,
                types: &types,
                r,
                vars: &vars,
                model: &m,
                picked: &picked,
                t: [[0; 6]; 6],
                prof: [0; 6],
                references: vec![],
                cuts: BTreeSet::new(),
                anchor,
            };
            check.t[0][1] = c;
            check.t[1][0] = alg.conv[c];
            check.prof[0] = profile(0, alg.conv[c]);
            check.prof[1] = profile(c, 0);
            check.visit(anchor);
            cuts.extend(check.cuts);
            let row: Vec<usize> = (0..k).flat_map(|p| (0..k).map(move |q| (p, q))).map(|(p, q)| picked[profile(p, q)]).collect();
            rows.insert(r.g, row);
        }
        if cuts.is_empty() {
            let digit = |x: usize| char::from_digit(x as u32, 36).unwrap();
            let quartets: Vec<String> = types
                .quads
                .iter()
                .zip(&vars)
                .filter(|&(_, &v)| value(&m, v))
                .map(|(q, _)| q.iter().map(|&x| digit(x)).collect())
                .collect();
            // every rule and its converse
            let mut all: BTreeMap<(usize, usize, usize), Vec<usize>> = BTreeMap::new();
            for ((c, a, b), row) in rows {
                let conv = (alg.conv[c], alg.conv[b], alg.conv[a]);
                let flipped: Vec<usize> = (0..k * k).map(|j| row[(j % k) * k + j / k]).collect();
                all.entry((c, a, b)).or_insert(row);
                all.entry(conv).or_insert(flipped);
            }
            let rules: Vec<String> = all
                .into_iter()
                .map(|((c, a, b), row)| [c, a, b].into_iter().chain(row).map(digit).collect())
                .collect();
            let cert = Cert::Quads {
                description: "rules that keep a class of four-point networks, found by the search `quads`".into(),
                quartets,
                rules,
            };
            assert!(check(alg, &cert), "a certificate of the search for quads fails its check");
            return Some(cert);
        }
        for cut in cuts {
            sat.clause(&cut);
        }
    }
    None
}
