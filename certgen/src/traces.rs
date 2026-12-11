//! Trace certificates (`Solution/Theory/TraceCertificate.lean`) for an algebra of the kind
//! `bounded` whose representations have been reduced to a few numbers of points: for each number
//! `n` of points, an `Order` with a linear certificate that no labelling of `n` points with the
//! known degrees and intersection tables exists.
//!
//! The data is stored in a file `catalog.bounded/S<s>N<n>/<index>.traces.json` next to the data
//! file of the certificate of the kind `bounded` (see `bounded.rs`), with:
//!
//! * `code`, the mask of the cycles of the algebra: the entry `(i, j)` of the intersection table
//!   of a pair with the label `k` is positive exactly when `(j, i, k)` is a cycle;
//! * `low`, `high`: bounds `low[k][j] ≤ entry (3, j) ≤ high[k][j]` of the row of the star atom
//!   `3` of the table of a pair with the label `k`, and `farLow[f]` a lower bound of the entry
//!   `(3, 4)` of a pair with the label `4` from a point with `f` far points (the facts
//!   `Trace.Limits`, proved by the theory of the algebra);
//! * `charts`: the possible graphs `[f, g]` of the star atom on the far points of a point (`f`
//!   vertices, `g` in hexadecimal as in `Solution/Theory/FarGraphs.lean`); their degree
//!   sequences are the lists `hists` of possible entries `(3, 4)` (`Trace.FarHist`);
//! * `orders`: for each number `n` of points, the bound `bound` (`U`), the possible `profiles`
//!   `[a, b, f]` (degrees of the atoms `1`, `2`, `4`), the pairs of indices of profiles
//!   `pairs` that are checked (the others follow by symmetry), and the certificate: `norm`, the
//!   `local` terms `[w, "size", p, i]` and `[w, "edge", p, i, j, a]`, the `traces`
//!   `[w, [a, b, c, d, e, f, g, h]]`, the `far` scores `[p, [[d, w], ...]]` and the `bonus`
//!   scores `[p, w]`.
//!
//! The generated modules are `<module>.Traces` (the facts and the lists of far entries),
//! `<module>.Trace<n>.Data` (the order), `<module>.Trace<n>.Pair<i>` (one `pairCheck` each) and
//! `<module>.Trace<n>` (the theorem `trace<n>`). For the pair checks, the problems of the tables
//! (`Trace.problem`) and the scores as polynomials with natural coefficients (`Trace.split` of
//! `Trace.compile`) are computed here and written as literals, which the kernel compares with
//! its own computation once and then evaluates on each table. The certificates were found with a linear
//! programming solver by another agent of this project and converted to this format.

use serde::Deserialize;
use std::fmt::Write as _;
use std::path::PathBuf;

/// The data of the trace certificates of an algebra.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Data {
    pub code: String,
    pub low: Vec<Vec<usize>>,
    pub high: Vec<Vec<usize>>,
    #[serde(rename = "farLow")]
    pub far_low: Vec<usize>,
    pub charts: Vec<(usize, String)>,
    pub orders: Vec<Order>,
}

/// The certificate of one number of points.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Order {
    pub n: usize,
    pub norm: i64,
    pub bound: i64,
    pub profiles: Vec<[usize; 3]>,
    pub pairs: Vec<[usize; 2]>,
    pub local: Vec<Vec<serde_json::Value>>,
    pub traces: Vec<(i64, [usize; 8])>,
    pub far: Vec<([usize; 3], Vec<(usize, i64)>)>,
    pub bonus: Vec<([usize; 3], i64)>,
}

/// The data file of the trace certificates of `name` (`S<s>N<n>/<index>`).
pub fn path(name: &str) -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/catalog.bounded")).join(format!("{name}.traces.json"))
}

/// Read the data, if there is a file.
pub fn load(name: &str) -> Option<Data> {
    let file = path(name);
    if !file.exists() {
        return None;
    }
    let text = std::fs::read_to_string(&file).unwrap_or_else(|e| panic!("cannot read {}: {e}", file.display()));
    Some(serde_json::from_str(&text).unwrap_or_else(|e| panic!("cannot parse {}: {e}", file.display())))
}

const HEADER: &str = "/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module
";

/// The edge `{u, v}` of a graph.
fn edge(g: u128, u: usize, v: usize) -> bool {
    g >> (10 * u.max(v) + u.min(v)) & 1 == 1
}

/// The degree sequences of the charts, without repetitions, in the order of first occurrence.
fn hists(charts: &[(usize, String)]) -> Vec<Vec<usize>> {
    let mut out: Vec<Vec<usize>> = Vec::new();
    for (f, g) in charts {
        let g = u128::from_str_radix(g.trim_start_matches("0x"), 16).unwrap_or_else(|_| panic!("bad graph {g}"));
        let h: Vec<usize> = (0..*f).map(|i| (0..*f).filter(|&j| edge(g, i, j)).count()).collect();
        if !out.contains(&h) {
            out.push(h);
        }
    }
    out
}

fn swap(p: [usize; 3]) -> [usize; 3] {
    [p[1], p[0], p[2]]
}

fn profile(p: &[usize; 3]) -> String {
    format!("({}, {}, {})", p[0], p[1], p[2])
}

fn int(w: i64) -> String {
    if w < 0 { format!("({w})") } else { format!("{w}") }
}

fn nat_list(v: &[usize]) -> String {
    let items: Vec<String> = v.iter().map(|x| x.to_string()).collect();
    format!("[{}]", items.join(", "))
}

fn matrix(rows: &[Vec<usize>]) -> String {
    let items: Vec<String> = rows
        .iter()
        .map(|r| format!("![{}]", r.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")))
        .collect();
    format!("![{}]", items.join(", "))
}

/// Check that the pairs of an order cover all pairs of profiles up to orientation and the
/// exchange of the middle atoms, as `Trace.covered` will.
fn check_pairs(o: &Order) {
    let reps: Vec<([usize; 3], [usize; 3])> = o.pairs.iter().map(|&[i, j]| (o.profiles[i], o.profiles[j])).collect();
    for &p in &o.profiles {
        for &q in &o.profiles {
            let ok = reps.iter().any(|&r| r == (p, q) || r == (q, p) || r == (swap(p), swap(q)) || r == (swap(q), swap(p)));
            assert!(ok, "the pair {p:?} {q:?} of order {} is not covered", o.n);
        }
    }
}

fn local_term(t: &[serde_json::Value]) -> String {
    let w = t[0].as_i64().expect("weight");
    let kind = t[1].as_str().expect("kind");
    let p: Vec<usize> = t[2].as_array().expect("profile").iter().map(|x| x.as_u64().unwrap() as usize).collect();
    let rest: Vec<String> = t[3..].iter().map(|x| x.as_u64().expect("label").to_string()).collect();
    match (kind, rest.len()) {
        ("size", 1) | ("edge", 3) => {}
        _ => panic!("bad local term {t:?}"),
    }
    format!("({}, .{kind} {} {})", int(w), profile(&[p[0], p[1], p[2]]), rest.join(" "))
}

/// The module with the facts and the lists of far entries.
fn facts_file(ns: &str, name: &str, data: &Data) -> String {
    let hs: Vec<String> = hists(&data.charts).iter().map(|h| nat_list(h)).collect();
    format!(
        "{HEADER}
public import Solution.Theory.TraceCertificate
public import Solution.Theory.CycleCode

/-!
# Facts for the trace certificates of {name}

The facts about the intersection tables of a representation of {name} that the trace
certificates use (`Solution.Theory.TraceCertificate`): the positive entries are given by the
cycles of the code, the row of the star atom `3` has the bounds `traceLow` and `traceHigh`, and
the far points of a point have at least `traceFarLow f` star neighbours among the far points
when there are `f` of them. The possible lists of these numbers are `traceHists`, the degree
sequences of the graphs of the star atom on the far points.
-/

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Trace

/-- The code of the atom structure. -/
abbrev traceCode : CycleCode := ⟨5, IntegralAtom.convCode 4, {}⟩

/-- Lower bounds of the entries `(3, j)` of the table of a pair with the label `k`. -/
def traceLow : Fin 5 → Fin 5 → ℕ := {}

/-- Upper bounds of the entries `(3, j)` of the table of a pair with the label `k`. -/
def traceHigh : Fin 5 → Fin 5 → ℕ := {}

/-- A lower bound of the entry `(3, 4)` of a pair with the label `4` from a point with `f` far
points. -/
def traceFarLow (f : ℕ) : ℕ := {}.getD f 0

/-- The facts. -/
def traceLimits : Limits where
  enabled k i j := traceCode.cyc j i k
  low := traceLow
  high := traceHigh
  farLow := traceFarLow

/-- The possible lists of the entries `(3, 4)` of the pairs at the far atom from a point. -/
def traceHists : List (List ℕ) := [
  {}]

end {ns}
",
        data.code,
        matrix(&data.low),
        matrix(&data.high),
        nat_list(&data.far_low),
        hs.join(",\n  ")
    )
}

/// The module with the order of `n` points.
fn data_file(own: &str, ns: &str, name: &str, o: &Order) -> String {
    let n = o.n;
    let local: Vec<String> = o.local.iter().map(|t| local_term(t)).collect();
    let traces: Vec<String> = o
        .traces
        .iter()
        .map(|(w, t)| format!("({}, ⟨{}⟩)", int(*w), t.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")))
        .collect();
    let far: Vec<String> = o
        .far
        .iter()
        .map(|(p, v)| {
            let items: Vec<String> = v.iter().map(|(d, w)| format!("({d}, {})", int(*w))).collect();
            format!("({}, [{}])", profile(p), items.join(", "))
        })
        .collect();
    let bonus: Vec<String> = o.bonus.iter().map(|(p, w)| format!("({}, {})", profile(p), int(*w))).collect();
    let profiles: Vec<String> = o.profiles.iter().map(profile).collect();
    let reps: Vec<String> =
        o.pairs.iter().map(|&[i, j]| format!("({}, {})", profile(&o.profiles[i]), profile(&o.profiles[j]))).collect();
    format!(
        "{HEADER}
public import {own}.Traces

/-!
# The trace certificate of {name} for {n} points

The certificate `cert{n}` and the order `order{n}` (`Solution.Theory.TraceCertificate`): the
possible profiles of the points, and the pairs of profiles whose pair checks are in the modules
`Trace{n}.Pair<i>`.
-/

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Trace

/-- The trace certificate for {n} points. -/
def cert{n} : Cert where
  norm := {}
  localRows := [{}]
  traces := [{}]
  far := lookup [] [{}]
  bonus := lookup 0 [{}]

/-- The order of {n} points. -/
def order{n} : Order where
  lim := traceLimits
  cert := cert{n}
  U := {}
  n := {n}
  profiles := [{}]
  hists := traceHists
  reps := [{}]

/-- The checks of the order other than the pairs. -/
theorem check{n} : order{n}.check = true := by decide +kernel

end {ns}
",
        o.norm,
        local.join(", "),
        traces.join(", "),
        far.join(", "),
        bonus.join(", "),
        o.bound,
        profiles.join(", "),
        reps.join(", ")
    )
}

/// The cycles of the code.
fn cyc(mask: u128, a: usize, b: usize, c: usize) -> bool {
    mask >> ((a * 5 + b) * 5 + c) & 1 == 1
}

const SWAP: [usize; 5] = [0, 2, 1, 3, 4];

fn deg(p: [usize; 3], c: usize) -> usize {
    [1, p[0], p[1], 5, p[2]][c]
}

fn mark(k: usize, c: usize) -> i64 {
    (k == c) as i64
}

/// `Trace.problem` for the facts of the data.
fn problem(data: &Data, mask: u128, p: [usize; 3], q: [usize; 3], k: usize) -> ([usize; 5], [usize; 5], [[usize; 5]; 5], [[usize; 5]; 5]) {
    let s_lo = |p: [usize; 3], k: usize, j: usize| -> usize {
        if k == 4 && j == 4 {
            data.far_low.get(p[2]).copied().unwrap_or(0)
        } else {
            data.low[k][j]
        }
    };
    let mut lo = [[0; 5]; 5];
    let mut hi = [[0; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            (lo[i][j], hi[i][j]) = if k == 0 {
                if i == j { (deg(q, i), deg(q, i)) } else { (0, 0) }
            } else if i == 3 {
                (s_lo(p, k, j), data.high[k][j])
            } else if j == 3 {
                (s_lo(q, k, i), data.high[k][i])
            } else if cyc(mask, j, i, k) {
                (1, deg(q, i).min(deg(p, j)))
            } else {
                (0, 0)
            };
        }
    }
    let rows = [0, 1, 2, 3, 4].map(|i| deg(q, i));
    let cols = [0, 1, 2, 3, 4].map(|i| deg(p, i));
    (rows, cols, lo, hi)
}

/// A monomial of `Trace.Term`.
#[derive(Clone, Copy)]
enum Term {
    Lin(usize),
    Quad(usize, usize),
    Ind(usize, usize),
}

fn cell_name(c: usize) -> String {
    format!(".c{}{}", c / 5, c % 5)
}

fn term_lean(t: Term) -> String {
    match t {
        Term::Lin(c) => format!(".lin {}", cell_name(c)),
        Term::Quad(c, d) => format!(".quad {} {}", cell_name(c), cell_name(d)),
        Term::Ind(c, v) => format!(".ind {} {v}", cell_name(c)),
    }
}

/// `Trace.part`: the constant and the monomials, with the cell map `sigma`.
fn part(o: &Order, p: [usize; 3], k: usize, sigma: &dyn Fn(usize, usize) -> usize) -> (i64, Vec<(i64, Term)>) {
    let bonus = o.bonus.iter().find(|(q, _)| *q == p).map_or(0, |b| b.1);
    let mut constant = o.norm * mark(k, 0) + mark(k, 0) * bonus;
    let mut terms = Vec::new();
    for t in &o.local {
        let w = t[0].as_i64().unwrap();
        let q: Vec<usize> = t[2].as_array().unwrap().iter().map(|x| x.as_u64().unwrap() as usize).collect();
        let args: Vec<usize> = t[3..].iter().map(|x| x.as_u64().unwrap() as usize).collect();
        if q != p {
            continue;
        }
        match t[1].as_str().unwrap() {
            "size" => constant += w * (mark(k, args[0]) - mark(k, 0) * deg(p, args[0]) as i64),
            _ => {
                let (i, j, a) = (args[0], args[1], args[2]);
                if k == i {
                    terms.push((w, Term::Lin(sigma(a, j))));
                }
                if k == j {
                    terms.push((-w, Term::Lin(sigma(a, i))));
                }
            }
        }
    }
    for (w, r) in &o.traces {
        let [a, b, c, d, e, f, g, h] = *r;
        terms.push((*w, Term::Quad(sigma(b, a), sigma(c, d))));
        terms.push((-w, Term::Quad(sigma(f, e), sigma(g, h))));
    }
    if k == 4 {
        if let Some((_, l)) = o.far.iter().find(|(q, _)| *q == p) {
            for &(d, w) in l {
                terms.push((w, Term::Ind(sigma(3, 4), d)));
            }
        }
    }
    (constant, terms)
}

/// `Trace.split (Trace.compile ...) (4 * U)` as a Lean literal of `NPoly`.
fn npoly(o: &Order, p: [usize; 3], q: [usize; 3], k: usize) -> String {
    let cell = |i: usize, j: usize| 5 * i + j;
    let sp = |p: [usize; 3]| [p[1], p[0], p[2]];
    let parts = [
        part(o, p, k, &|i, j| cell(i, j)),
        part(o, q, k, &|i, j| cell(j, i)),
        part(o, sp(p), SWAP[k], &|i, j| cell(SWAP[i], SWAP[j])),
        part(o, sp(q), SWAP[k], &|i, j| cell(SWAP[j], SWAP[i])),
    ];
    let constant: i64 = parts.iter().map(|x| x.0).sum();
    let terms: Vec<(i64, Term)> = parts.into_iter().flat_map(|x| x.1).collect();
    let bound = 4 * o.bound;
    let pos: Vec<String> = terms.iter().filter(|t| t.0 > 0).map(|t| format!("({}, {})", t.0, term_lean(t.1))).collect();
    let neg: Vec<String> = terms.iter().filter(|t| t.0 < 0).map(|t| format!("({}, {})", -t.0, term_lean(t.1))).collect();
    format!("⟨[{}], [{}], {}, {}⟩", pos.join(", "), neg.join(", "), (constant - bound).max(0), (bound - constant).max(0))
}

fn row_lean(r: &[usize; 5]) -> String {
    format!("⟨{}⟩", r.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "))
}

fn table_lean(t: &[[usize; 5]; 5]) -> String {
    format!("⟨{}⟩", t.iter().map(row_lean).collect::<Vec<_>>().join(", "))
}

/// The module with the check of the pair `i` of the order of `n` points.
fn pair_file(own: &str, ns: &str, name: &str, data: &Data, o: &Order, i: usize) -> String {
    let n = o.n;
    let mask = u128::from_str_radix(data.code.trim_start_matches("0x"), 16).expect("code");
    let [a, b] = o.pairs[i];
    let (pp, qq) = (o.profiles[a], o.profiles[b]);
    let (p, q) = (profile(&pp), profile(&qq));
    let mut cases = Vec::new();
    for k in 0..5 {
        if k == 0 && pp != qq {
            continue;
        }
        let (rows, cols, lo, hi) = problem(data, mask, pp, qq, k);
        cases.push(format!(
            "({k}, ⟨{}, {}, {}, {}⟩,
    {})",
            row_lean(&rows),
            row_lean(&cols),
            table_lean(&lo),
            table_lean(&hi),
            npoly(o, pp, qq, k)
        ));
    }
    format!(
        "{HEADER}
public import {own}.Trace{n}.Data

/-!
# A pair check of the trace certificate of {name} for {n} points

The four scores of a pair of points of the profiles `{p}` and `{q}` are at most
`4 * U` for every table of the pair (`Solution.Theory.TraceCertificate`). For each label, the
problem of the tables and the score as a polynomial with natural coefficients are given as
literals, which the check compares with `problem` and `split (compile ...)`.
-/

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Trace

/-- The problems and polynomials of the pair of profiles `{p}` and `{q}`. -/
def cases{n}_{i} : List (Fin 5 × Problem × NPoly) := [
  {}]

/-- The pair check of the profiles `{p}` and `{q}`. -/
theorem pair{n}_{i} : pairCheck order{n}.lim order{n}.cert order{n}.U {p} {q} cases{n}_{i} = true := by
  decide +kernel

end {ns}
",
        cases.join(",
  ")
    )
}

/// The module with the theorem for `n` points.
fn order_file(own: &str, ns: &str, name: &str, o: &Order) -> String {
    let n = o.n;
    let mut imports = String::new();
    for i in 0..o.pairs.len() {
        writeln!(imports, "public import {own}.Trace{n}.Pair{i}").unwrap();
    }
    let mut chain = String::new();
    for i in 0..o.pairs.len() {
        write!(chain, "PairsOK.cons pair{n}_{i} <| ").unwrap();
    }
    chain.push_str("PairsOK.nil");
    let profiles: Vec<String> = o.profiles.iter().map(profile).collect();
    format!(
        "{HEADER}
{imports}
/-!
# No representation of {name} has {n} points

By the trace certificate `cert{n}` (`Solution.Theory.TraceCertificate`), given the facts
`traceLimits`, the possible profiles of the points and the possible lists `traceHists` of far
entries.
-/

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Trace

/-- The pair checks of the order of {n} points. -/
theorem pairs{n} : order{n}.Pairs :=
  {chain}

/-- No labelling of {n} points with the facts `traceLimits`, whose points have the profiles
{} and lists of far entries in `traceHists`, exists. -/
theorem trace{n} {{X : Type*}} [Fintype X] {{L : X → X → Fin 5}} (w : World traceLimits L)
    (size : Fintype.card X = {n}) (allowed : ∀ x, sample L x ∈ [{}])
    (far : ∀ x, ∃ h ∈ traceHists, FarHist L x h) (x₀ : X) : False :=
  order{n}.impossible check{n} pairs{n} w size allowed far x₀

end {ns}
",
        profiles.iter().map(|p| format!("`{p}`")).collect::<Vec<_>>().join(", "),
        profiles.join(", ")
    )
}

/// The modules of the trace certificates of the algebra with the module `module` (in `Solution`),
/// if it has a data file.
pub fn files(own: &str, ns: &str, name: &str, data_name: &str) -> Vec<(String, String)> {
    let Some(data) = load(data_name) else { return Vec::new() };
    let mut files = vec![(format!("{own}.Traces"), facts_file(ns, name, &data))];
    for o in &data.orders {
        check_pairs(o);
        files.push((format!("{own}.Trace{}.Data", o.n), data_file(own, ns, name, o)));
        for i in 0..o.pairs.len() {
            files.push((format!("{own}.Trace{}.Pair{i}", o.n), pair_file(own, ns, name, &data, o, i)));
        }
        files.push((format!("{own}.Trace{}", o.n), order_file(own, ns, name, o)));
    }
    files.into_iter().map(|(m, t)| (m, crate::bounded::wrap_long(&t))).collect()
}

/// `certgen traces <S<s>N<n>/<index>> <repo-root> [total]`: write the trace modules of one
/// algebra alone (the module names follow the catalog; `total` is the number of algebras of
/// the type, for the name of the algebra).
pub fn main(args: &[String]) {
    let name = &args[0];
    let root = PathBuf::from(&args[1]);
    let (ty, index) = name.split_once('/').expect("S<s>N<n>/<index>");
    let total = args.get(2).map(|t| format!("_{{{t}}}")).unwrap_or_default();
    let digits = &ty[1..];
    let (s, n) = digits.split_once('N').expect("S<s>N<n>");
    let s: usize = s.parse().unwrap();
    let n: usize = n.parse().unwrap();
    let atoms = 1 + s + 2 * n;
    let own = format!("Solution.Catalog.Atoms{atoms}.{ty}.RA{index}");
    let ns = format!("RACatalog.{ty}.RA{index}");
    let files = files(&own, &ns, &format!("${index}{total}$"), name);
    assert!(!files.is_empty(), "no data file {}", path(name).display());
    for (module, text) in files {
        for line in text.lines() {
            assert!(line.chars().count() <= 100, "line too long: {line}");
        }
        let file = root.join(module.replace('.', "/")).with_extension("lean");
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, text).unwrap_or_else(|e| panic!("cannot write {}: {e}", file.display()));
    }
}
