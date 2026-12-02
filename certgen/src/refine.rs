//! A general search for refinements with a local strategy (certificates of kind `refinement`).
//!
//! A *split* of an algebra says, for each of its diversity atoms that is symmetric or the first of
//! a pair of nonsymmetric atoms (its *base atoms*, in the order of the codes), how it is refined:
//! a pair `[s, n]` asks for `s` symmetric atoms and `n` pairs of nonsymmetric atoms below it. For
//! a nonsymmetric atom `r`, `s` is 0, and each of the `n` pairs consists of an atom below `r` and
//! its converse, below the converse of `r`. For a symmetric atom `a` both kinds are allowed: the
//! two atoms of a pair are then both below `a`. These are all the ways in which the converse can
//! act on the atoms below one atom or one pair, up to renaming them.
//!
//! The refinement has the atoms of the split, numbered as in the catalog: the identity, the
//! symmetric atoms (those below the first base atom first), and then the pairs, each atom directly
//! followed by its converse. Its cycles are unknown. Each class of triples of its atoms under the
//! Peircean transformations whose image is a cycle of the algebra is a Boolean variable, and the
//! map onto the algebra is the one given by the split. The search is counterexample-guided:
//!
//! * The clauses that are always present are the second half of `CycleCode.checkQuotient` (every
//!   cycle of the algebra on the image of an atom `x` is the image of a cycle on `x`; the first
//!   half holds by the choice of the variables), and lex-leader constraints for a set of
//!   symmetries of the search: renamings of the atoms below one base atom (with the exchange of
//!   the two atoms of a pair below a symmetric atom), combined with the automorphisms of the
//!   algebra that preserve the split. Each constraint is a prefix of the full lex-leader
//!   constraint, so the set of models is only reduced to fewer representatives of each orbit.
//! * A model of the clauses is a candidate cycle set. For each defect `(c, a, b)` of it (up to the
//!   symmetry `(c, a, b) ~ (c~, b~, a~)`) the strategy row is a small exact problem: a label for
//!   each side `(p, q)` with the conditions `left`, `right` and `pair` of `IsStrategy` in
//!   `Solution/Theory/Strategy.lean`. It is solved by a separate SAT call. When it has no solution,
//!   disjoint sets of sides without a consistent choice (each minimal under removing one side) are
//!   extracted, and the strategy conditions on those sides are added to the main problem, with one
//!   new variable per side and possible answer. These clauses hold for every cycle set that has a
//!   strategy, so an unsatisfiable main problem proves that no refinement of this split has one.
//! * A candidate whose defects all have rows is checked for associativity, which the Lean checker
//!   requires of the refinement (`LawfulAtomStructure`); a failure adds the clause that one of the
//!   two cycles is absent or a witness of their composition is present.
//!
//! The answer is exact: a certificate (checked again by `is_quotient`, `is_strategy` and the
//! associativity of the atom structure read back from it), or the proof by the SAT solver that the
//! split admits no refinement with a local strategy. The result is deterministic: the solver is
//! deterministic and everything is done in a fixed order.
//!
//! `certgen refine <s> <n> <index> <split> [--seconds T] [--out file] [catalog.json]` runs the
//! search for one algebra, where a split is written as `s.n,s.n,...`, one entry per base atom.
//! `certgen refine-sweep <list> <dmin> <dmax> <seconds> <log> <certs.json> [catalog.json]` runs it
//! for the algebras of a list (lines `s,n,index`) and every split, up to the automorphisms of the
//! algebra, whose number of diversity atoms is between `dmin` and `dmax`, each in a separate
//! process with a time limit, on `CERTGEN_THREADS` threads (2 by default).
//! `certgen refine-brute <s> <n> <index> <split> [catalog.json]` decides a small split by
//! enumerating every cycle set, independently of the SAT encoding, for validation.

use crate::catalog::{automorphisms, Algebra, Catalog, Cert};
use crate::certify::{digits, is_quotient, is_strategy, strategy_rows};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write as _;
use std::path::Path;
use std::time::Instant;
use varisat::{ExtendFormula, Lit, Solver};

/// For each base atom, the numbers of symmetric atoms and of pairs below it.
pub type Split = Vec<(usize, usize)>;

pub fn parse_split(text: &str) -> Split {
    text.split(',')
        .map(|e| {
            let (s, n) = e.split_once('.').unwrap_or_else(|| panic!("bad split entry {e}"));
            (s.parse().unwrap(), n.parse().unwrap())
        })
        .collect()
}

pub fn split_text(split: &[(usize, usize)]) -> String {
    split.iter().map(|(s, n)| format!("{s}.{n}")).collect::<Vec<_>>().join(",")
}

/// The base atoms: the symmetric diversity atoms and the first atom of each pair.
pub fn bases(alg: &Algebra) -> Vec<usize> {
    alg.div().filter(|&x| alg.conv[x] >= x).collect()
}

/// Whether the split has the right shape for the algebra.
pub fn valid(alg: &Algebra, split: &[(usize, usize)]) -> bool {
    let b = bases(alg);
    split.len() == b.len()
        && b.iter().zip(split).all(|(&u, &(s, n))| if alg.conv[u] == u { s + n >= 1 } else { s == 0 && n >= 1 })
}

/// The atoms of the refinement of a split.
struct Layout {
    m: usize,
    conv: Vec<usize>,
    pi: Vec<usize>,
    /// For each base atom, its symmetric atoms and the first atoms of its pairs.
    sym: Vec<Vec<usize>>,
    pairs: Vec<Vec<usize>>,
    nsym: usize,
    npairs: usize,
}

fn layout(alg: &Algebra, split: &[(usize, usize)]) -> Layout {
    let b = bases(alg);
    let nsym: usize = split.iter().map(|x| x.0).sum();
    let npairs: usize = split.iter().map(|x| x.1).sum();
    let m = 1 + nsym + 2 * npairs;
    let mut conv: Vec<usize> = (0..m).collect();
    let mut pi = vec![0; m];
    let (mut sym, mut pairs) = (vec![vec![]; b.len()], vec![vec![]; b.len()]);
    let mut next = 1;
    for (i, &u) in b.iter().enumerate() {
        for _ in 0..split[i].0 {
            pi[next] = u;
            sym[i].push(next);
            next += 1;
        }
    }
    for (i, &u) in b.iter().enumerate() {
        for _ in 0..split[i].1 {
            pi[next] = u;
            pi[next + 1] = alg.conv[u];
            conv[next] = next + 1;
            conv[next + 1] = next;
            pairs[i].push(next);
            next += 2;
        }
    }
    Layout { m, conv, pi, sym, pairs, nsym, npairs }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum L {
    F,
    T,
    V(usize),
}

/// The triangle variables of a refinement.
struct Tri {
    m: usize,
    conv: Vec<usize>,
    /// For each triple of diversity atoms, 0 when it cannot be a cycle, otherwise its variable.
    var: Vec<usize>,
    /// A representative of the class of each variable (index 0 unused).
    keys: Vec<(usize, usize, usize)>,
}

impl Tri {
    fn new(alg: &Algebra, lay: &Layout) -> Tri {
        let (m, conv, pi) = (lay.m, &lay.conv, &lay.pi);
        let mut var = vec![0; m * m * m];
        let mut keys = vec![(0, 0, 0)];
        for x in 1..m {
            for y in 1..m {
                for z in 1..m {
                    if !alg.ok(pi[x], pi[y], pi[z]) || var[(x * m + y) * m + z] != 0 {
                        continue;
                    }
                    let v = keys.len();
                    keys.push((x, y, z));
                    for (u, w, t) in [
                        (x, y, z),
                        (conv[x], z, y),
                        (z, conv[y], x),
                        (y, conv[z], conv[x]),
                        (conv[y], conv[x], conv[z]),
                        (conv[z], x, conv[y]),
                    ] {
                        var[(u * m + w) * m + t] = v;
                    }
                }
            }
        }
        Tri { m, conv: conv.clone(), var, keys }
    }

    fn t(&self, x: usize, y: usize, z: usize) -> L {
        if x == 0 {
            return if y == z { L::T } else { L::F };
        }
        if y == 0 {
            return if x == z { L::T } else { L::F };
        }
        if z == 0 {
            return if y == self.conv[x] { L::T } else { L::F };
        }
        match self.var[(x * self.m + y) * self.m + z] {
            0 => L::F,
            v => L::V(v),
        }
    }

    fn nt(&self) -> usize {
        self.keys.len() - 1
    }
}

/// The main SAT problem.
struct Cnf {
    solver: Solver<'static>,
    nv: usize,
    ncl: usize,
}

impl Cnf {
    fn var(&mut self) -> usize {
        self.nv += 1;
        self.nv
    }

    /// The clause (and of `neg`) -> (or of `pos`), unless it is trivially true.
    fn clause(&mut self, neg: &[L], pos: &[L]) {
        let mut c: Vec<Lit> = Vec::with_capacity(neg.len() + pos.len());
        for l in neg {
            match *l {
                L::F => return,
                L::T => {}
                L::V(v) => c.push(Lit::from_dimacs(-(v as isize))),
            }
        }
        for l in pos {
            match *l {
                L::T => return,
                L::F => {}
                L::V(v) => c.push(Lit::from_dimacs(v as isize)),
            }
        }
        self.solver.add_clause(&c);
        self.ncl += 1;
    }
}

enum Inner {
    Row(Vec<(usize, usize, usize)>),
    Cores(Vec<Vec<(usize, usize)>>),
}

/// The strategy row of the defect `(c, a, b)` under the cycles `tv`, or disjoint sets of sides,
/// each minimal under removing one side, that have no consistent answers.
fn inner(m: usize, conv: &[usize], tv: &dyn Fn(usize, usize, usize) -> bool, (c, a, b): (usize, usize, usize), maxcores: usize) -> Inner {
    let mut sides = vec![];
    for p in 1..m {
        for q in 1..m {
            if tv(p, q, c) && (p, q) != (a, b) {
                sides.push((p, q));
            }
        }
    }
    let ns = sides.len();
    let lit = |v: usize, pos: bool| Lit::from_dimacs(if pos { v as isize } else { -(v as isize) });
    let mut solver = Solver::new();
    let mut nv = ns;
    let mut opts: Vec<Vec<(usize, usize)>> = vec![];
    for (i, &(p, q)) in sides.iter().enumerate() {
        let mut o = vec![];
        for s in 1..m {
            if tv(a, s, p) && tv(b, conv[q], s) {
                nv += 1;
                o.push((s, nv));
            }
        }
        let mut cl: Vec<Lit> = o.iter().map(|&(_, v)| lit(v, true)).collect();
        cl.push(lit(i + 1, false));
        solver.add_clause(&cl);
        opts.push(o);
    }
    for i in 0..ns {
        let (p, q) = sides[i];
        for j in i..ns {
            let (p2, q2) = sides[j];
            for r in 1..m {
                if !tv(p, r, p2) || !tv(r, q2, q) {
                    continue;
                }
                for &(s, v) in &opts[i] {
                    for &(s2, v2) in &opts[j] {
                        if i == j && s != s2 {
                            continue;
                        }
                        if !tv(s, r, s2) {
                            if v == v2 {
                                solver.add_clause(&[lit(v, false)]);
                            } else {
                                solver.add_clause(&[lit(v, false), lit(v2, false)]);
                            }
                        }
                    }
                }
            }
        }
    }
    let all: Vec<Lit> = (1..=ns).map(|v| lit(v, true)).collect();
    solver.assume(&all);
    if solver.solve().unwrap() {
        let model = solver.model().unwrap();
        let mut val = vec![false; nv + 1];
        for l in model {
            if l.is_positive() && (l.to_dimacs() as usize) <= nv {
                val[l.to_dimacs() as usize] = true;
            }
        }
        let row = (0..ns)
            .map(|i| {
                let (s, _) = *opts[i].iter().find(|&&(_, v)| val[v]).unwrap();
                (sides[i].0, sides[i].1, s)
            })
            .collect();
        return Inner::Row(row);
    }
    let mut cores = vec![];
    let mut removed = vec![false; ns + 1];
    loop {
        let mut core: Vec<usize> = solver.failed_core().unwrap().iter().map(|l| l.to_dimacs() as usize).collect();
        core.sort();
        let mut k = 0;
        while k < core.len() {
            let trial: Vec<Lit> = core.iter().enumerate().filter(|&(i, _)| i != k).map(|(_, &v)| lit(v, true)).collect();
            solver.assume(&trial);
            if solver.solve().unwrap() {
                k += 1;
            } else {
                let mut nc: Vec<usize> = solver.failed_core().unwrap().iter().map(|l| l.to_dimacs() as usize).collect();
                nc.sort();
                k = core[..k].iter().filter(|v| nc.contains(v)).count();
                core = nc;
            }
        }
        for &v in &core {
            removed[v] = true;
        }
        cores.push(core.iter().map(|&v| sides[v - 1]).collect());
        if cores.len() >= maxcores {
            break;
        }
        let rest: Vec<Lit> = (1..=ns).filter(|&v| !removed[v]).map(|v| lit(v, true)).collect();
        solver.assume(&rest);
        if solver.solve().unwrap() {
            break;
        }
    }
    Inner::Cores(cores)
}

/// The symmetries of the search, as permutations of the atoms of the refinement, at most `cap`
/// of them, without the identity.
fn symmetries(alg: &Algebra, split: &[(usize, usize)], lay: &Layout, cap: usize) -> Vec<Vec<usize>> {
    let b = bases(alg);
    let s = alg.div().filter(|&x| alg.conv[x] == x).count();
    let n = (alg.k - 1 - s) / 2;
    let base_of = |x: usize| if alg.conv[x] >= x { x } else { alg.conv[x] };
    let idx = |x: usize| b.iter().position(|&u| u == x).unwrap();
    let mut autos = vec![];
    for f in automorphisms(s, n) {
        let k = alg.k;
        let is_auto = (0..k).all(|x| (0..k).all(|y| (0..k).all(|z| alg.ok(x, y, z) == alg.ok(f[x], f[y], f[z]))));
        if is_auto && b.iter().all(|&u| split[idx(base_of(f[u]))] == split[idx(u)]) {
            autos.push(f);
        }
    }
    // the factors: for each base atom, the permutations of its symmetric atoms, and of its pairs
    // with the exchange of the two atoms of each pair when the base atom is symmetric
    let mut factors: Vec<Vec<Vec<usize>>> = vec![];
    for (i, &u) in b.iter().enumerate() {
        factors.push(crate::catalog::permutations(split[i].0));
        let flips = if alg.conv[u] == u { 1usize << split[i].1 } else { 1 };
        let mut v = vec![];
        for p in crate::catalog::permutations(split[i].1) {
            for e in 0..flips {
                let mut q = p.clone();
                q.push(e);
                v.push(q);
            }
        }
        factors.push(v);
    }
    let mut out = vec![];
    let identity: Vec<usize> = (0..lay.m).collect();
    for f in &autos {
        let mut odo = vec![0usize; factors.len()];
        loop {
            let mut g = vec![0usize; lay.m];
            for (i, &u) in b.iter().enumerate() {
                let w = idx(base_of(f[u]));
                let flip = f[u] != b[w];
                let ps = &factors[2 * i][odo[2 * i]];
                for (t, &x) in lay.sym[i].iter().enumerate() {
                    g[x] = lay.sym[w][ps[t]];
                }
                let pp = &factors[2 * i + 1][odo[2 * i + 1]];
                let e = pp[split[i].1];
                for (t, &x) in lay.pairs[i].iter().enumerate() {
                    let y = lay.pairs[w][pp[t]];
                    let swap = flip ^ (e >> t & 1 == 1);
                    g[x] = if swap { y + 1 } else { y };
                    g[x + 1] = if swap { y } else { y + 1 };
                }
            }
            if g != identity {
                out.push(g);
                if out.len() >= cap {
                    return out;
                }
            }
            // next element of the product
            let mut j = factors.len();
            let mut wrapped = true;
            while j > 0 {
                j -= 1;
                odo[j] += 1;
                if odo[j] < factors[j].len() {
                    wrapped = false;
                    break;
                }
                odo[j] = 0;
            }
            if wrapped {
                break;
            }
        }
    }
    out
}

/// A defect and what is encoded of its strategy row in the main problem.
struct Defect {
    c: usize,
    a: usize,
    b: usize,
    side_idx: BTreeMap<(usize, usize), usize>,
    sides: Vec<(usize, usize)>,
    opts: Vec<Vec<(usize, usize)>>,
    pairs: BTreeSet<(usize, usize)>,
}

pub enum Outcome {
    Found(Cert),
    /// The solver proved that no refinement of the split has a local strategy.
    Impossible,
    Timeout,
}

pub struct Stats {
    pub rounds: usize,
    pub cores: usize,
    pub vars: usize,
    pub clauses: usize,
    pub symmetries: usize,
    /// Seconds in the main solver, in the rows of the defects, and in adding clauses.
    pub t_solve: f64,
    pub t_rows: f64,
    pub t_add: f64,
    pub triangles: usize,
}

/// Options of the search; the defaults are those used by `certify`.
pub struct Options {
    pub lexlen: usize,
    pub symcap: usize,
    pub maxcores: usize,
    pub addk: usize,
    pub deadline: Option<Instant>,
    pub verbose: bool,
}

impl Default for Options {
    fn default() -> Options {
        Options { lexlen: 40, symcap: 2000, maxcores: 16, addk: 1000, deadline: None, verbose: false }
    }
}

/// Search for a refinement of the split with a local strategy.
pub fn search(alg: &Algebra, split: &[(usize, usize)], opt: &Options) -> (Outcome, Stats) {
    assert!(valid(alg, split), "the split {} does not fit the algebra", split_text(split));
    let lay = layout(alg, split);
    let tri = Tri::new(alg, &lay);
    let (m, conv, pi) = (lay.m, &lay.conv, &lay.pi);
    let nt = tri.nt();
    let mut cnf = Cnf { solver: Solver::new(), nv: nt, ncl: 0 };
    // the quotient condition
    for rho in 1..m {
        for a in alg.div() {
            for b in alg.div() {
                if alg.ok(a, b, pi[rho]) {
                    let mut pos = vec![];
                    for p in 1..m {
                        for q in 1..m {
                            if pi[p] == a && pi[q] == b {
                                pos.push(tri.t(p, q, rho));
                            }
                        }
                    }
                    cnf.clause(&[], &pos);
                }
            }
        }
    }
    // lex-leader constraints: the assignment is at most its image under each symmetry
    let syms = symmetries(alg, split, &lay, opt.symcap);
    for g in &syms {
        let mut prev = L::T;
        let mut cnt = 0;
        for v in 1..=nt {
            let (x, y, z) = tri.keys[v];
            let L::V(w) = tri.t(g[x], g[y], g[z]) else { panic!("a symmetry does not preserve the variables") };
            if w == v {
                continue;
            }
            cnt += 1;
            cnf.clause(&[prev, L::V(v)], &[L::V(w)]);
            if cnt >= opt.lexlen {
                break;
            }
            let e = L::V(cnf.var());
            cnf.clause(&[prev], &[L::V(v), L::V(w), e]);
            cnf.clause(&[prev, L::V(v), L::V(w)], &[e]);
            prev = e;
        }
    }
    // the defects, up to (c, a, b) ~ (c~, b~, a~)
    let mut defects: Vec<Defect> = vec![];
    for c in 0..m {
        for a in 1..m {
            for b in 1..m {
                if tri.t(a, b, c) == L::F {
                    continue;
                }
                let mirror = (conv[c], conv[b], conv[a]);
                if mirror < (c, a, b) && tri.t(mirror.1, mirror.2, mirror.0) != L::F {
                    continue;
                }
                defects.push(Defect {
                    c,
                    a,
                    b,
                    side_idx: BTreeMap::new(),
                    sides: vec![],
                    opts: vec![],
                    pairs: BTreeSet::new(),
                });
            }
        }
    }
    let nd = defects.len();
    let mut stats = Stats { rounds: 0, cores: 0, vars: 0, clauses: 0, symmetries: syms.len(), triangles: nt, t_solve: 0.0, t_rows: 0.0, t_add: 0.0 };
    let mut start = 0;
    loop {
        stats.rounds += 1;
        stats.vars = cnf.nv;
        stats.clauses = cnf.ncl;
        if opt.deadline.is_some_and(|d| Instant::now() > d) {
            return (Outcome::Timeout, stats);
        }
        let clock = Instant::now();
        let sat = cnf.solver.solve().unwrap();
        stats.t_solve += clock.elapsed().as_secs_f64();
        if !sat {
            return (Outcome::Impossible, stats);
        }
        let mut val = vec![false; cnf.nv + 1];
        for l in cnf.solver.model().unwrap() {
            if l.is_positive() && (l.to_dimacs() as usize) <= cnf.nv {
                val[l.to_dimacs() as usize] = true;
            }
        }
        let ev = |l: L| match l {
            L::F => false,
            L::T => true,
            L::V(v) => val[v],
        };
        let tv = |x: usize, y: usize, z: usize| ev(tri.t(x, y, z));
        let clock = Instant::now();
        let mut cores: Vec<(usize, Vec<(usize, usize)>)> = vec![];
        let mut nfail = 0;
        for j in 0..nd {
            let di = (start + j) % nd;
            let d = &defects[di];
            if !tv(d.a, d.b, d.c) {
                continue;
            }
            if let Inner::Cores(cs) = inner(m, conv, &tv, (d.c, d.a, d.b), opt.maxcores) {
                nfail += 1;
                cores.extend(cs.into_iter().map(|core| (di, core)));
                if nfail >= opt.addk {
                    start = di + 1;
                    break;
                }
            }
        }
        stats.t_rows += clock.elapsed().as_secs_f64();
        let clock = Instant::now();
        if cores.is_empty() {
            // the mirrored defects, which have rows by symmetry, and associativity
            if let Some((r, q, p, s, t)) = assoc_failure(m, &tv) {
                // (r, q, p) and (s, t, q) are cycles and no q' has (q', t, p) and (r, s, q')
                let mut pos = vec![];
                for q2 in 0..m {
                    let (l1, l2) = (tri.t(q2, t, p), tri.t(r, s, q2));
                    if l1 == L::F || l2 == L::F {
                        continue;
                    }
                    pos.push(if !ev(l1) { l1 } else { l2 });
                }
                cnf.clause(&[tri.t(r, q, p), tri.t(s, t, q)], &pos);
                continue;
            }
            match certificate(alg, split, &lay, &tri, &tv, opt.maxcores) {
                Ok(cert) => return (Outcome::Found(cert), stats),
                Err((c, a, b, cs)) => {
                    // cannot happen for the mirror of a defect with a row; handled anyway
                    for core in cs {
                        let di = defects.len();
                        defects.push(Defect {
                            c,
                            a,
                            b,
                            side_idx: BTreeMap::new(),
                            sides: vec![],
                            opts: vec![],
                            pairs: BTreeSet::new(),
                        });
                        cores.push((di, core));
                    }
                }
            }
        }
        for (di, core) in &cores {
            stats.cores += 1;
            let d = &mut defects[*di];
            let (c, a, b) = (d.c, d.a, d.b);
            let mut ids = vec![];
            for &(p, q) in core {
                let id = match d.side_idx.get(&(p, q)) {
                    Some(&id) => id,
                    None => {
                        let mut o = vec![];
                        for s in 1..m {
                            let (l1, l2) = (tri.t(a, s, p), tri.t(b, conv[q], s));
                            if l1 == L::F || l2 == L::F {
                                continue;
                            }
                            let v = cnf.var();
                            cnf.clause(&[L::V(v)], &[l1]);
                            cnf.clause(&[L::V(v)], &[l2]);
                            o.push((s, v));
                        }
                        let pos: Vec<L> = o.iter().map(|&(_, v)| L::V(v)).collect();
                        cnf.clause(&[tri.t(a, b, c), tri.t(p, q, c)], &pos);
                        let id = d.sides.len();
                        d.side_idx.insert((p, q), id);
                        d.sides.push((p, q));
                        d.opts.push(o);
                        id
                    }
                };
                ids.push(id);
            }
            ids.sort();
            for x in 0..ids.len() {
                for y in x..ids.len() {
                    let (i, j) = (ids[x], ids[y]);
                    if !d.pairs.insert((i, j)) {
                        continue;
                    }
                    let ((p, q), (p2, q2)) = (d.sides[i], d.sides[j]);
                    for r in 1..m {
                        let (t1, t2) = (tri.t(p, r, p2), tri.t(r, q2, q));
                        if t1 == L::F || t2 == L::F {
                            continue;
                        }
                        for &(s, v) in &d.opts[i] {
                            for &(s2, v2) in &d.opts[j] {
                                if i == j && s != s2 {
                                    continue;
                                }
                                cnf.clause(&[L::V(v), L::V(v2), t1, t2], &[tri.t(s, r, s2)]);
                            }
                        }
                    }
                }
            }
        }
        stats.t_add += clock.elapsed().as_secs_f64();
        if opt.verbose {
            eprintln!("  round {} cores {} vars {} clauses {}", stats.rounds, stats.cores, cnf.nv, cnf.ncl);
        }
    }
}

/// A failure of associativity of the cycles `tv`: cycles `(r, q, p)` and `(s, t, q)` with no
/// `q'` such that `(q', t, p)` and `(r, s, q')` are cycles.
fn assoc_failure(m: usize, tv: &dyn Fn(usize, usize, usize) -> bool) -> Option<(usize, usize, usize, usize, usize)> {
    for r in 0..m {
        for q in 0..m {
            for p in 0..m {
                if !tv(r, q, p) {
                    continue;
                }
                for s in 0..m {
                    for t in 0..m {
                        if tv(s, t, q) && !(0..m).any(|q2| tv(q2, t, p) && tv(r, s, q2)) {
                            return Some((r, q, p, s, t));
                        }
                    }
                }
            }
        }
    }
    None
}

/// The name of the `i`-th atom of a refinement.
fn letter(i: usize) -> String {
    ((b'a' + i as u8) as char).to_string()
}

/// The certificate of a cycle set whose defects all have rows, checked again after it is read
/// back in the format of the catalog; or a defect without a row and its cores.
#[allow(clippy::type_complexity)]
fn certificate(
    alg: &Algebra,
    split: &[(usize, usize)],
    lay: &Layout,
    tri: &Tri,
    tv: &dyn Fn(usize, usize, usize) -> bool,
    maxcores: usize,
) -> Result<Cert, (usize, usize, usize, Vec<Vec<(usize, usize)>>)> {
    let (m, conv) = (lay.m, &lay.conv);
    assert!(m <= 26, "too many atoms to name");
    let mut rows = vec![vec![0usize; m * m]; m * m * m];
    for c in 0..m {
        for a in 1..m {
            for b in 1..m {
                if !tv(a, b, c) {
                    continue;
                }
                match inner(m, conv, tv, (c, a, b), maxcores) {
                    Inner::Row(row) => {
                        for (p, q, s) in row {
                            rows[(c * m + a) * m + b][p * m + q] = s;
                        }
                    }
                    Inner::Cores(cs) => return Err((c, a, b, cs)),
                }
            }
        }
    }
    let rows: Vec<String> = rows.iter().map(|r| digits(r)).collect();
    let symm: Vec<String> = (0..lay.nsym).map(letter).collect();
    let nsymm: Vec<String> = (0..lay.npairs).map(|j| letter(lay.nsym + j)).collect();
    let name = |x: usize| {
        if x <= lay.nsym {
            symm[x - 1].clone()
        } else {
            let j = (x - lay.nsym - 1) / 2;
            if (x - lay.nsym - 1) % 2 == 0 { nsymm[j].clone() } else { format!("{}~", nsymm[j]) }
        }
    };
    let cycles: Vec<String> = (1..=tri.nt())
        .filter(|&v| {
            let (x, y, z) = tri.keys[v];
            tv(x, y, z)
        })
        .map(|v| {
            let (x, y, z) = tri.keys[v];
            format!("{}{}{}", name(x), name(y), name(z))
        })
        .collect();
    let description = describe(alg, split, lay, &name);
    let cert = Cert::Refinement { description, symm, nsymm, cycles, map: lay.pi.clone(), rows };
    assert!(check(alg, &cert), "a certificate of the refinement search fails its check");
    Ok(cert)
}

fn describe(alg: &Algebra, split: &[(usize, usize)], lay: &Layout, name: &dyn Fn(usize) -> String) -> String {
    let mut parts = vec![];
    for (i, &u) in bases(alg).iter().enumerate() {
        let mut atoms: Vec<String> = lay.sym[i].iter().map(|&x| name(x)).collect();
        atoms.extend(lay.pairs[i].iter().map(|&x| format!("{} and {}", name(x), name(x + 1))));
        let what = if alg.conv[u] == u {
            format!("{} by {}", alg.names[u], atoms.join(", "))
        } else {
            format!("{} by {}, and {} by their converses", alg.names[u], atoms.iter().map(|x| x.split(' ').next().unwrap().to_string()).collect::<Vec<_>>().join(", "), alg.names[alg.conv[u]])
        };
        if split[i] != (1, 0) {
            parts.push(what);
        }
    }
    format!(
        "an integral atom structure with {} diversity atoms whose cycles were found by a SAT search \
         (`certgen refine`, split {}), which replaces {}",
        lay.m - 1,
        split_text(split),
        parts.join("; ")
    )
}

/// The checks of the Lean side on a refinement certificate, done on the atom structure that is
/// read back from it: the map is a quotient map, the rows are a local strategy, and the
/// refinement is associative.
pub fn check(alg: &Algebra, cert: &Cert) -> bool {
    let Cert::Refinement { symm, nsymm, cycles, map, rows, .. } = cert else { return false };
    let b = Algebra::new(symm, nsymm, cycles);
    map.len() == b.k && is_quotient(&b, alg, map) && is_strategy(&b, rows) && b.associative()
}

/// The certificate as the JSON object of the catalog.
pub fn cert_json(cert: &Cert) -> serde_json::Value {
    let Cert::Refinement { description, symm, nsymm, cycles, map, rows } = cert else { panic!() };
    serde_json::json!({
        "description": description, "symm": symm, "nsymm": nsymm, "cycles": cycles, "map": map, "rows": rows
    })
}

/// The splits whose refinements have `d` diversity atoms, one of each orbit under the
/// automorphisms of the algebra, in lexicographic order of a list of entries in which each entry
/// is ordered by its number of atoms and then by its number of symmetric atoms, decreasing.
pub fn splits(alg: &Algebra, d: usize) -> Vec<Split> {
    let b = bases(alg);
    let s = alg.div().filter(|&x| alg.conv[x] == x).count();
    let n = (alg.k - 1 - s) / 2;
    let k = alg.k;
    let autos: Vec<Vec<usize>> = automorphisms(s, n)
        .into_iter()
        .filter(|f| (0..k).all(|x| (0..k).all(|y| (0..k).all(|z| alg.ok(x, y, z) == alg.ok(f[x], f[y], f[z])))))
        .collect();
    let options = |u: usize, t: usize| -> Vec<(usize, usize)> {
        if alg.conv[u] == u {
            (0..=t / 2).map(|n| (t - 2 * n, n)).collect()
        } else if t % 2 == 0 {
            vec![(0, t / 2)]
        } else {
            vec![]
        }
    };
    let mut out = vec![];
    fn rec(
        i: usize,
        left: usize,
        b: &[usize],
        options: &dyn Fn(usize, usize) -> Vec<(usize, usize)>,
        cur: &mut Split,
        out: &mut Vec<Split>,
    ) {
        if i == b.len() {
            if left == 0 {
                out.push(cur.clone());
            }
            return;
        }
        for t in 1..=left {
            for o in options(b[i], t) {
                cur.push(o);
                rec(i + 1, left - t, b, options, cur, out);
                cur.pop();
            }
        }
    }
    rec(0, d, &b, &options, &mut vec![], &mut out);
    let base_of = |x: usize| if alg.conv[x] >= x { x } else { alg.conv[x] };
    let idx = |x: usize| b.iter().position(|&u| u == x).unwrap();
    let canon = |sp: &Split| -> Split {
        autos
            .iter()
            .map(|f| {
                let mut img = sp.clone();
                for (i, &u) in b.iter().enumerate() {
                    img[idx(base_of(f[u]))] = sp[i];
                }
                img
            })
            .min()
            .unwrap()
    };
    let mut seen = BTreeSet::new();
    out.into_iter().filter(|sp| seen.insert(canon(sp))).collect()
}

/// Decide a small split by enumerating every cycle set that maps onto the cycles of the algebra,
/// with `is_quotient`, associativity and `strategy_rows` of the certificate finder. Returns the
/// number of cycle sets that have a strategy.
pub fn brute(alg: &Algebra, split: &[(usize, usize)]) -> usize {
    let lay = layout(alg, split);
    let tri = Tri::new(alg, &lay);
    let nt = tri.nt();
    assert!(nt <= 24, "{nt} variables are too many to enumerate");
    let symm: Vec<String> = (0..lay.nsym).map(letter).collect();
    let nsymm: Vec<String> = (0..lay.npairs).map(|j| letter(lay.nsym + j)).collect();
    let name = |x: usize| {
        if x <= lay.nsym {
            symm[x - 1].clone()
        } else {
            let j = (x - lay.nsym - 1) / 2;
            if (x - lay.nsym - 1) % 2 == 0 { nsymm[j].clone() } else { format!("{}~", nsymm[j]) }
        }
    };
    let mut found = 0;
    for mask in 0u64..1 << nt {
        let cycles: Vec<String> = (1..=nt)
            .filter(|&v| mask >> (v - 1) & 1 == 1)
            .map(|v| {
                let (x, y, z) = tri.keys[v];
                format!("{}{}{}", name(x), name(y), name(z))
            })
            .collect();
        let b = Algebra::new(&symm, &nsymm, &cycles);
        if is_quotient(&b, alg, &lay.pi) && b.associative() && strategy_rows(&b).is_some() {
            found += 1;
        }
    }
    found
}

fn load(path: &Path, s: usize, n: usize, index: usize) -> Algebra {
    let catalog = Catalog::load(path);
    let entry = catalog.types.iter().find(|t| t.symm.len() == s && t.nsymm.len() == n).expect("no such type");
    Algebra::new(&entry.symm, &entry.nsymm, &entry.algebras[index - 1].cycles)
}

/// `certgen refine ...`: one search; prints one line `RESULT ...`.
pub fn main_one(args: &[String], path: &Path) {
    let (s, n, index): (usize, usize, usize) = (args[0].parse().unwrap(), args[1].parse().unwrap(), args[2].parse().unwrap());
    let split = parse_split(&args[3]);
    let mut opt = Options::default();
    let mut out = None;
    let mut given: Option<String> = None;
    let mut i = 4;
    while i < args.len() {
        match args[i].as_str() {
            "--seconds" => {
                opt.deadline = Some(Instant::now() + std::time::Duration::from_secs_f64(args[i + 1].parse().unwrap()));
                i += 1;
            }
            "--out" => {
                out = Some(args[i + 1].clone());
                i += 1;
            }
            "--lex" => {
                opt.lexlen = args[i + 1].parse().unwrap();
                i += 1;
            }
            "--symcap" => {
                opt.symcap = args[i + 1].parse().unwrap();
                i += 1;
            }
            "--maxcores" => {
                opt.maxcores = args[i + 1].parse().unwrap();
                i += 1;
            }
            "--addk" => {
                opt.addk = args[i + 1].parse().unwrap();
                i += 1;
            }
            "--verbose" => opt.verbose = true,
            "--algebra" => {
                given = Some(args[i + 1].clone());
                i += 1;
            }
            x => panic!("unknown argument {x}"),
        }
        i += 1;
    }
    // `--algebra a,b/r/abb,aar,...` gives the algebra (symmetric atoms, nonsymmetric atoms, cycles)
    // without reading the catalog, which the sweep does for its many short searches
    let alg = match given {
        Some(text) => {
            let parts: Vec<Vec<String>> =
                text.split('/').map(|x| x.split(',').filter(|y| !y.is_empty()).map(str::to_string).collect()).collect();
            Algebra::new(&parts[0], &parts[1], &parts[2])
        }
        None => load(path, s, n, index),
    };
    let t0 = Instant::now();
    let (outcome, st) = search(&alg, &split, &opt);
    let what = match &outcome {
        Outcome::Found(cert) => {
            assert!(check(&alg, cert));
            if let Some(out) = out {
                std::fs::write(out, serde_json::to_string(&cert_json(cert)).unwrap()).unwrap();
            }
            "FOUND"
        }
        Outcome::Impossible => "NONE",
        Outcome::Timeout => "TIMEOUT",
    };
    println!(
        "RESULT {s} {n} {index} {} {what} {:.2} rounds {} cores {} triangles {} symmetries {} vars {} clauses {} solve {:.2} rows {:.2} add {:.2}",
        split_text(&split),
        t0.elapsed().as_secs_f64(),
        st.rounds,
        st.cores,
        st.triangles,
        st.symmetries,
        st.vars,
        st.clauses,
        st.t_solve,
        st.t_rows,
        st.t_add
    );
}

/// `certgen refine-brute ...`.
pub fn main_brute(args: &[String], path: &Path) {
    let (s, n, index): (usize, usize, usize) = (args[0].parse().unwrap(), args[1].parse().unwrap(), args[2].parse().unwrap());
    let split = parse_split(&args[3]);
    let alg = load(path, s, n, index);
    let found = brute(&alg, &split);
    println!("BRUTE {s} {n} {index} {} {}", split_text(&split), if found > 0 { "FOUND" } else { "NONE" });
}

/// `certgen refine-splits <s> <n> <index> <d>`: the splits that the sweep tries.
pub fn main_splits(args: &[String], path: &Path) {
    let (s, n, index, d): (usize, usize, usize, usize) =
        (args[0].parse().unwrap(), args[1].parse().unwrap(), args[2].parse().unwrap(), args[3].parse().unwrap());
    let alg = load(path, s, n, index);
    for sp in splits(&alg, d) {
        println!("{}", split_text(&sp));
    }
}

/// The options of the searches of the sweep, as they are written in the field `search`: fewer
/// cores per failing row than the default, which makes the main problem smaller.
const SWEEP_OPTIONS: &str = "maxcores=1";

/// The options of a search written as `key=value` words after the split, as in the field
/// `search` of the catalog: `maxcores`, `addk`, `lex`, `symcap`.
pub fn parse_options(words: &[&str]) -> Options {
    let mut opt = Options::default();
    for w in words {
        let (k, v) = w.split_once('=').unwrap_or_else(|| panic!("bad option {w}"));
        let v: usize = v.parse().unwrap_or_else(|_| panic!("bad option {w}"));
        match k {
            "maxcores" => opt.maxcores = v,
            "addk" => opt.addk = v,
            "lex" => opt.lexlen = v,
            "symcap" => opt.symcap = v,
            _ => panic!("unknown option {w}"),
        }
    }
    opt
}

/// `certgen refine-sweep <list> <dmin> <dmax> <seconds> <log> <certs.json> [catalog.json]`.
pub fn main_sweep(args: &[String], path: &Path) {
    let list = std::fs::read_to_string(&args[0]).unwrap();
    let (dmin, dmax): (usize, usize) = (args[1].parse().unwrap(), args[2].parse().unwrap());
    let seconds: f64 = args[3].parse().unwrap();
    let log = args[4].clone();
    let certs = args[5].clone();
    let threads: usize = std::env::var("CERTGEN_THREADS").ok().and_then(|x| x.parse().ok()).unwrap_or(2);
    let done: BTreeSet<String> = std::fs::read_to_string(&log)
        .unwrap_or_default()
        .lines()
        .filter_map(|l| {
            let w: Vec<&str> = l.split_whitespace().collect();
            (w.len() > 5 && w[0] == "RESULT").then(|| format!("{} {} {} {}", w[1], w[2], w[3], w[4]))
        })
        .collect();
    let solved: BTreeSet<String> = std::fs::read_to_string(&log)
        .unwrap_or_default()
        .lines()
        .filter_map(|l| {
            let w: Vec<&str> = l.split_whitespace().collect();
            (w.len() > 5 && w[0] == "RESULT" && w[5] == "FOUND").then(|| format!("{} {} {}", w[1], w[2], w[3]))
        })
        .collect();
    let algs: Vec<(usize, usize, usize)> = list
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let v: Vec<usize> = l.trim().split(',').map(|x| x.parse().unwrap()).collect();
            (v[0], v[1], v[2])
        })
        .collect();
    let catalog = Catalog::load(path);
    let mut tasks: Vec<(usize, usize, usize, String, String)> = vec![];
    for d in dmin..=dmax {
        for &(s, n, i) in &algs {
            let entry = catalog.types.iter().find(|t| t.symm.len() == s && t.nsymm.len() == n).unwrap();
            let alg = Algebra::new(&entry.symm, &entry.nsymm, &entry.algebras[i - 1].cycles);
            let given = format!("{}/{}/{}", entry.symm.join(","), entry.nsymm.join(","), entry.algebras[i - 1].cycles.join(","));
            for sp in splits(&alg, d) {
                let key = format!("{s} {n} {i} {}", split_text(&sp));
                if !done.contains(&key) {
                    tasks.push((s, n, i, split_text(&sp), given.clone()));
                }
            }
        }
    }
    eprintln!("{} searches", tasks.len());
    let exe = std::env::current_exe().unwrap();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let solved = std::sync::Mutex::new(solved);
    let io = std::sync::Mutex::new(());
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| loop {
                let j = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                let Some((s, n, i, sp, given)) = tasks.get(j) else { break };
                if solved.lock().unwrap().contains(&format!("{s} {n} {i}")) {
                    continue;
                }
                let tmp = format!("{log}.cert.{j}.json");
                let mut child = std::process::Command::new(&exe)
                    .args(["refine", &s.to_string(), &n.to_string(), &i.to_string(), sp, "--seconds", &seconds.to_string(), "--out", &tmp, "--algebra", given])
                    .args(SWEEP_OPTIONS.split_whitespace().flat_map(|kv| {
                        let (k, v) = kv.split_once('=').unwrap();
                        [format!("--{k}"), v.to_string()]
                    }))
                    .arg(path)
                    .stdout(std::process::Stdio::piped())
                    .stderr(std::process::Stdio::null())
                    .spawn()
                    .unwrap();
                let t0 = Instant::now();
                let mut killed = false;
                loop {
                    if child.try_wait().unwrap().is_some() {
                        break;
                    }
                    if t0.elapsed().as_secs_f64() > seconds + 5.0 {
                        let _ = child.kill();
                        killed = true;
                        let _ = child.wait();
                        break;
                    }
                    std::thread::sleep(std::time::Duration::from_millis(if t0.elapsed().as_secs_f64() < 1.0 { 2 } else { 50 }));
                }
                let mut text = String::new();
                if !killed {
                    use std::io::Read as _;
                    child.stdout.take().unwrap().read_to_string(&mut text).unwrap();
                }
                let line = text.lines().find(|l| l.starts_with("RESULT")).map(str::to_string).unwrap_or_else(|| {
                    format!("RESULT {s} {n} {i} {sp} {} {:.2}", if killed { "TIMEOUT" } else { "ERROR" }, t0.elapsed().as_secs_f64())
                });
                let _guard = io.lock().unwrap();
                let mut f = std::fs::OpenOptions::new().create(true).append(true).open(&log).unwrap();
                writeln!(f, "{line}").unwrap();
                let w: Vec<&str> = line.split_whitespace().collect();
                if w[5] == "FOUND" {
                    solved.lock().unwrap().insert(format!("{s} {n} {i}"));
                    let cert: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&tmp).unwrap()).unwrap();
                    let entry = serde_json::json!({
                        "symm": s, "nsymm": n, "index": i, "kind": "refinement", "certificate": cert,
                        "split": sp, "search": format!("refine {sp} {SWEEP_OPTIONS}"),
                        "atoms": parse_split(sp).iter().map(|&(a, b)| a + 2 * b).sum::<usize>(),
                        "seconds": w[6].parse::<f64>().unwrap()
                    });
                    let mut all: Vec<serde_json::Value> =
                        std::fs::read_to_string(&certs).ok().and_then(|t| serde_json::from_str(&t).ok()).unwrap_or_default();
                    all.push(entry);
                    std::fs::write(&certs, serde_json::to_string_pretty(&all).unwrap()).unwrap();
                    let _ = std::fs::remove_file(&tmp);
                }
                eprintln!("{line}");
            });
        }
    });
}

/// `certgen refine-lean <certs.json> <position> <out.lean> [catalog.json]`: the scratch Lean file
/// of an entry of a list of certificates written by `refine-sweep`, after checking it again.
pub fn main_lean(args: &[String], path: &Path) {
    let all: Vec<serde_json::Value> = serde_json::from_str(&std::fs::read_to_string(&args[0]).unwrap()).unwrap();
    let e = &all[args[1].parse::<usize>().unwrap()];
    let (s, n, index) = (e["symm"].as_u64().unwrap() as usize, e["nsymm"].as_u64().unwrap() as usize, e["index"].as_u64().unwrap() as usize);
    let c = &e["certificate"];
    let strings = |x: &serde_json::Value| -> Vec<String> { x.as_array().unwrap().iter().map(|y| y.as_str().unwrap().to_string()).collect() };
    let cert = Cert::Refinement {
        description: c["description"].as_str().unwrap().to_string(),
        symm: strings(&c["symm"]),
        nsymm: strings(&c["nsymm"]),
        cycles: strings(&c["cycles"]),
        map: c["map"].as_array().unwrap().iter().map(|y| y.as_u64().unwrap() as usize).collect(),
        rows: strings(&c["rows"]),
    };
    let alg = load(path, s, n, index);
    assert!(check(&alg, &cert), "the certificate fails its check");
    std::fs::write(&args[2], crate::catalog::proof_file_with(path, s, n, index, cert)).unwrap();
    println!("checked and written: type ({s}, {n}) algebra {index}");
}
