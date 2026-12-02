//! Refutations by lemmas from the pebble game of `game.rs`, as a certificate in chunks.
//!
//! The game gives the classes of networks that occur in no representation, each with the round
//! in which it was found. A class found in round `r` on `n` points has a cycle on one of its
//! pairs such that every extension by a witness of the cycle contains a class of an earlier
//! round, or of round `r` on more points. Such a cycle and one such class for every extension is
//! a lemma, and the lemmas that the network on a single point depends on are a refutation.
//!
//! The number of lemmas depends very much on the choice of the cycle. For every network the
//! cycles are tried in the order of their numbers of extensions, and of the first `TRIES` cycles
//! that work, the one with the fewest classes that are not lemmas yet is taken. A class is
//! also covered by a lemma for its image under an automorphism of the atoms, so only one class of
//! each orbit becomes a lemma.
//!
//! The lemmas are ordered by round and then by decreasing number of points, so that every lemma
//! depends only on earlier ones, and cut into chunks of at most `CHUNK` lemmas that are checked
//! by separate Lean theorems.

use crate::catalog::{permutations, Algebra, Cert, Lemma};
use crate::game::{self, canonical as canon, Dead, Net as Mat};
use std::collections::HashMap;

/// The number of working cycles that are compared for a lemma.
const TRIES: usize = 6;

/// The largest number of lemmas of a chunk.
const CHUNK: usize = 128;

const NONE: u32 = u32::MAX;

/// The permutations of the atoms that fix the identity atom and preserve the cycles, the
/// identity first.
pub fn automorphisms(alg: &Algebra) -> Vec<Vec<usize>> {
    let k = alg.k;
    let mut auts: Vec<Vec<usize>> = permutations(k - 1)
        .into_iter()
        .map(|p| std::iter::once(0).chain(p.iter().map(|x| x + 1)).collect::<Vec<usize>>())
        .filter(|s| (0..k).all(|a| (0..k).all(|b| (0..k).all(|c| alg.ok(a, b, c) == alg.ok(s[a], s[b], s[c])))))
        .collect();
    auts.sort();
    auts
}

/// A lemma: its network, numbered so that the cycle is on the first points, the cycle, the
/// extensions by a witness in lexicographic order, and a class in each of them.
struct Found {
    round: u32,
    n: usize,
    net: Mat,
    cycle: [usize; 4],
    exts: Vec<[u8; 8]>,
    kids: Vec<u32>,
}

struct Search<'a> {
    alg: &'a Algebra,
    /// The largest number of points of a network.
    top: usize,
    auts: Vec<Vec<usize>>,
    ents: Vec<(u32, usize, Mat)>,
    map: HashMap<(usize, u64), u32>,
    /// Whether the class, or its image under an automorphism, is or will be a lemma.
    chosen: Vec<bool>,
    lemma_of: Vec<u32>,
    lemmas: Vec<Found>,
}

impl Search<'_> {
    /// The consistent extensions of the network by a witness of the cycle `(i, j, a, b)`, in
    /// lexicographic order of the labels of the edges from the points to the witness.
    fn extensions(&self, m: &Mat, n: usize, cycle: [usize; 4]) -> Vec<[u8; 8]> {
        let [i, j, a, b] = cycle;
        let mut out = Vec::new();
        let mut lab = [0u8; 8];
        let mut k = 0usize;
        loop {
            if k == n {
                out.push(lab);
                if k == 0 {
                    break;
                }
                k -= 1;
                continue;
            }
            lab[k] += 1;
            if lab[k] as usize >= self.alg.k {
                if k == 0 {
                    break;
                }
                k -= 1;
                continue;
            }
            let l = lab[k] as usize;
            if (k == i && l != a) || (k == j && self.alg.conv[l] != b) {
                continue;
            }
            if (0..k).all(|p| self.alg.ok(m[p][k] as usize, l, lab[p] as usize)) {
                k += 1;
                if k < n {
                    lab[k] = 0;
                }
            }
        }
        out
    }

    /// The work of the Lean checker for the extensions of a network: for every point, the number
    /// of consistent labellings of the edges from the earlier points times the number of these
    /// points.
    fn work(&self, m: &Mat, n: usize, cycle: [usize; 4]) -> usize {
        let [i, j, a, b] = cycle;
        let mut work = 0;
        let mut lab = [0u8; 8];
        let mut k = 0usize;
        loop {
            if k == n {
                if k == 0 {
                    break;
                }
                k -= 1;
                continue;
            }
            if lab[k] == 0 {
                work += k + 1;
            }
            lab[k] += 1;
            if lab[k] as usize >= self.alg.k {
                if k == 0 {
                    break;
                }
                k -= 1;
                continue;
            }
            let l = lab[k] as usize;
            if (k == i && l != a) || (k == j && self.alg.conv[l] != b) {
                continue;
            }
            if (0..k).all(|p| self.alg.ok(m[p][k] as usize, l, lab[p] as usize)) {
                k += 1;
                if k < n {
                    lab[k] = 0;
                }
            }
        }
        work
    }

    /// The class of a network or of its image under an automorphism: one that is chosen when
    /// there is one.
    fn lookup(&self, c: usize, sub: &Mat) -> Option<u32> {
        let mut found = None;
        for s in &self.auts {
            let mut t: Mat = [[0; 9]; 9];
            for x in 0..c {
                for y in 0..c {
                    t[x][y] = s[sub[x][y] as usize] as u8;
                }
            }
            if let Some(&ei) = self.map.get(&(c, canon(c, &t))) {
                if self.chosen[ei as usize] {
                    return Some(ei);
                }
                if found.is_none() {
                    found = Some(ei);
                }
            }
        }
        found
    }

    /// A class of smaller rank that the extension contains, on points that include the witness:
    /// a chosen one when there is one, and then one on the fewest points.
    fn child(&self, ext: &Mat, en: usize, rank: (u32, usize)) -> Option<u32> {
        let mut best: Option<(bool, usize, u32, u32)> = None;
        for mask in 1..1u32 << en {
            let c = mask.count_ones() as usize;
            if c > self.top || mask >> (en - 1) & 1 == 0 {
                continue;
            }
            let sel: Vec<usize> = (0..en).filter(|x| mask >> x & 1 == 1).collect();
            let mut sub: Mat = [[0; 9]; 9];
            for (x, &sx) in sel.iter().enumerate() {
                for (y, &sy) in sel.iter().enumerate() {
                    sub[x][y] = ext[sx][sy];
                }
            }
            if let Some(ei) = self.lookup(c, &sub) {
                let (round, n, _) = self.ents[ei as usize];
                if round < rank.0 || (round == rank.0 && n > rank.1) {
                    let cand = (!self.chosen[ei as usize], c, round, ei);
                    if best.map_or(true, |b| cand < b) {
                        best = Some(cand);
                    }
                }
            }
        }
        best.map(|b| b.3)
    }

    fn extend(&self, m: &Mat, n: usize, lab: &[u8; 8]) -> Mat {
        let mut e = *m;
        for q in 0..n {
            e[q][n] = lab[q];
            e[n][q] = self.alg.conv[lab[q] as usize] as u8;
        }
        e
    }

    /// Makes the class a lemma, after the classes that it depends on, unless the class or an
    /// image of it is a lemma already.
    fn prove(&mut self, ei: u32) {
        if self.lemma_of[ei as usize] != NONE {
            return;
        }
        let (round, n, m) = self.ents[ei as usize];
        if let Some(x) = self.lookup(n, &m) {
            if self.lemma_of[x as usize] != NONE {
                self.lemma_of[ei as usize] = self.lemma_of[x as usize];
                return;
            }
        }
        self.chosen[ei as usize] = true;
        let rank = (round, n);
        let alg = self.alg;
        // the cycles that no point of the network witnesses, with their extensions
        let mut cycles: Vec<([usize; 4], Vec<[u8; 8]>)> = Vec::new();
        for i in 0..n {
            for j in 0..n {
                for a in alg.div() {
                    for b in alg.div() {
                        let fine = if i == j {
                            alg.conv[a] == b && (0..n).all(|k| k == i || m[i][k] as usize != a)
                        } else {
                            alg.ok(a, b, m[i][j] as usize)
                                && (0..n).all(|k| k == i || k == j || m[i][k] as usize != a || m[k][j] as usize != b)
                        };
                        if fine {
                            cycles.push(([i, j, a, b], self.extensions(&m, n, [i, j, a, b])));
                        }
                    }
                }
            }
        }
        cycles.sort_by_key(|c| c.1.len());
        let mut choice: Option<[usize; 4]> = None;
        let (mut best, mut working) = (usize::MAX, 0);
        'cycles: for (cycle, exts) in &cycles {
            let mut fresh = Vec::new();
            for lab in exts {
                match self.child(&self.extend(&m, n, lab), n + 1, rank) {
                    Some(c) if !self.chosen[c as usize] => fresh.push(c),
                    Some(_) => {}
                    None => continue 'cycles,
                }
            }
            fresh.sort();
            fresh.dedup();
            if fresh.len() < best {
                best = fresh.len();
                choice = Some(*cycle);
            }
            working += 1;
            if best == 0 || working >= TRIES {
                break;
            }
        }
        let [i, j, a, b] = choice.expect("no cycle works for a dead class");
        // number the points so that the cycle comes first, and the other points in the order in
        // which the Lean checker, which labels the edges to the witness point by point, has the
        // least work
        let mut first = vec![i];
        if j != i {
            first.push(j);
        }
        let rest: Vec<usize> = (0..n).filter(|&k| k != i && k != j).collect();
        let cycle = [0, usize::from(j != i), a, b];
        let numbered = |order: &[usize]| {
            let mut net: Mat = [[0; 9]; 9];
            for x in 0..n {
                for y in 0..n {
                    net[x][y] = m[order[x]][order[y]];
                }
            }
            net
        };
        let mut orders: Vec<Vec<usize>> = permutations(rest.len())
            .into_iter()
            .map(|p| first.iter().copied().chain(p.iter().map(|&x| rest[x])).collect())
            .collect();
        orders.sort();
        let order = orders.into_iter().min_by_key(|order| self.work(&numbered(order), n, cycle)).unwrap();
        let net = numbered(&order);
        let exts = self.extensions(&net, n, cycle);
        let kids: Vec<u32> =
            exts.iter().map(|lab| self.child(&self.extend(&net, n, lab), n + 1, rank).unwrap()).collect();
        let mut distinct = kids.clone();
        distinct.sort();
        distinct.dedup();
        for c in distinct {
            self.prove(c);
        }
        self.lemma_of[ei as usize] = self.lemmas.len() as u32;
        self.lemmas.push(Found { round, n, net, cycle, exts, kids });
    }

    /// An automorphism and points of the network `e` on `en` points that form a copy of the
    /// image of the network `m` on `n` points.
    fn copy(&self, m: &Mat, n: usize, e: &Mat, en: usize) -> Option<(usize, Vec<usize>)> {
        fn rec(s: &[usize], m: &Mat, n: usize, e: &Mat, en: usize, pts: &mut Vec<usize>) -> bool {
            let x = pts.len();
            if x == n {
                return true;
            }
            for p in 0..en {
                if !pts.contains(&p) && (0..x).all(|y| s[m[x][y] as usize] == e[p][pts[y]] as usize) {
                    pts.push(p);
                    if rec(s, m, n, e, en, pts) {
                        return true;
                    }
                    pts.pop();
                }
            }
            false
        }
        for (u, s) in self.auts.iter().enumerate() {
            let mut pts = Vec::new();
            if rec(s, m, n, e, en, &mut pts) {
                return Some((u, pts));
            }
        }
        None
    }
}

/// The certificate in chunks for the dead classes of a game in which the network on a single
/// point died.
pub fn certificate(alg: &Algebra, top: usize, dead: &[Dead]) -> Cert {
    let auts = automorphisms(alg);
    let mut search = Search {
        alg,
        top,
        auts,
        ents: Vec::with_capacity(dead.len()),
        map: HashMap::with_capacity(dead.len()),
        chosen: vec![false; dead.len()],
        lemma_of: vec![NONE; dead.len()],
        lemmas: Vec::new(),
    };
    let mut root = None;
    for (idx, d) in dead.iter().enumerate() {
        let m = game::decode(alg, d.n, d.code);
        if d.n == 1 {
            root = Some(idx as u32);
        }
        search.map.insert((d.n, canon(d.n, &m)), idx as u32);
        search.ents.push((d.round, d.n, m));
    }
    search.prove(root.expect("the network on a single point is not dead"));
    // the lemmas by round and then by decreasing number of points: every lemma depends only on
    // earlier ones
    let mut order: Vec<usize> = (0..search.lemmas.len()).collect();
    order.sort_by_key(|&t| (search.lemmas[t].round, std::cmp::Reverse(search.lemmas[t].n), t));
    let mut place = vec![0; order.len()];
    for (new, &old) in order.iter().enumerate() {
        place[old] = new;
    }
    let mut sizes: Vec<usize> = Vec::new();
    let mut level = None;
    let mut lemmas = Vec::with_capacity(order.len());
    for &old in &order {
        let f = &search.lemmas[old];
        if level != Some((f.round, f.n)) || *sizes.last().unwrap() == CHUNK {
            sizes.push(0);
            level = Some((f.round, f.n));
        }
        *sizes.last_mut().unwrap() += 1;
        // a copy that was found for an earlier extension is used again when it fits
        let mut copies: Vec<(usize, usize, Vec<usize>)> = Vec::new();
        let by = f
            .exts
            .iter()
            .zip(&f.kids)
            .map(|(lab, &kid)| {
                let c = search.lemma_of[kid as usize] as usize;
                let child = &search.lemmas[c];
                let ext = search.extend(&f.net, f.n, lab);
                let fits = |(c2, u, pts): &(usize, usize, Vec<usize>)| {
                    *c2 == c
                        && (0..child.n).all(|x| {
                            (0..child.n).all(|y| search.auts[*u][child.net[x][y] as usize] == ext[pts[x]][pts[y]] as usize)
                        })
                };
                let at = copies.iter().position(fits).unwrap_or_else(|| {
                    let (u, pts) = search.copy(&child.net, child.n, &ext, f.n + 1).expect("no copy of a lemma");
                    copies.push((c, u, pts));
                    copies.len() - 1
                });
                assert!(place[c] < place[old]);
                let (_, u, pts) = &copies[at];
                [place[c], *u].into_iter().chain(pts.iter().copied()).collect()
            })
            .collect();
        let net = (0..f.n).map(|x| (0..f.n).map(|y| (b'0' + f.net[x][y]) as char).collect()).collect();
        lemmas.push(Lemma { net, cycle: f.cycle.to_vec(), by });
    }
    Cert::Chunks { automorphisms: search.auts.clone(), sizes, lemmas }
}

/// A refutation by lemmas in chunks with `pebbles` pebbles.
pub fn find(alg: &Algebra, pebbles: usize) -> Option<Cert> {
    // `CERTGEN_GAME_THREADS` is the number of threads of one game, when several algebras are
    // searched in parallel
    let threads = std::env::var("CERTGEN_GAME_THREADS")
        .or_else(|_| std::env::var("CERTGEN_THREADS"))
        .ok()
        .and_then(|x| x.parse().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |x| x.get()));
    let dead = game::play(alg, pebbles, threads)?;
    Some(certificate(alg, pebbles - 1, &dead))
}

/// Plays the game with `pebbles` pebbles on every algebra of the catalog with four diversity
/// atoms that has no certificate, and prints for each whether the network on a single point
/// dies, with the number of dead classes. This is a survey: it stores nothing. The games of
/// different algebras run in parallel, on `CERTGEN_THREADS` threads, each on one thread.
pub fn survey(path: &std::path::Path, pebbles: usize) {
    let catalog = crate::catalog::Catalog::load(path);
    let mut tasks = Vec::new();
    for entry in &catalog.types {
        if entry.symm.len() + 2 * entry.nsymm.len() != 4 {
            continue;
        }
        for (i, alg) in entry.algebras.iter().enumerate() {
            if alg.cert.is_none() {
                let a = Algebra::new(&entry.symm, &entry.nsymm, &alg.cycles);
                tasks.push((entry.symm.len(), entry.nsymm.len(), i + 1, a));
            }
        }
    }
    let threads = std::env::var("CERTGEN_THREADS")
        .ok()
        .and_then(|x| x.parse().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |x| x.get()));
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..threads.max(1) {
            scope.spawn(|| {
                while let Some((s, n, i, alg)) = tasks.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                    let start = std::time::Instant::now();
                    let outcome = match game::play(alg, pebbles, 1) {
                        Some(dead) => {
                            let rounds = dead.iter().map(|d| d.round).max().unwrap_or(0);
                            format!("refuted, {} dead classes in {rounds} rounds", dead.len())
                        }
                        None => "not refuted".to_string(),
                    };
                    println!("type ({s}, {n}) algebra {i}: {outcome} ({:.0} s)", start.elapsed().as_secs_f64());
                }
            });
        }
    });
}

/// Plays the game with `pebbles` pebbles on one algebra of the catalog, `certgen game <s> <n>
/// <index> <pebbles> [--out certificate.json] [catalog.json]`, on `CERTGEN_THREADS` threads, and
/// prints the verdict in the format of the sweeps: `s,n,index pebbles refuted|survived seconds`.
/// A refutation is written as a certificate in chunks, as one JSON object with the fields
/// `symm`, `nsymm`, `index`, `kind`, `pebbles` and `certificate`.
pub fn one(args: &[String]) {
    let mut rest: Vec<&String> = Vec::new();
    let mut out = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == "--out" {
            out = it.next().cloned();
        } else {
            rest.push(a);
        }
    }
    let (s, n, index, pebbles): (usize, usize, usize, usize) =
        (rest[0].parse().unwrap(), rest[1].parse().unwrap(), rest[2].parse().unwrap(), rest[3].parse().unwrap());
    let path = rest.get(4).map(std::path::PathBuf::from).unwrap_or_else(crate::catalog::default_path);
    let catalog = crate::catalog::Catalog::load(&path);
    let entry = catalog.types.iter().find(|t| t.symm.len() == s && t.nsymm.len() == n).expect("no such type");
    let alg = Algebra::new(&entry.symm, &entry.nsymm, &entry.algebras[index - 1].cycles);
    let threads = std::env::var("CERTGEN_THREADS")
        .ok()
        .and_then(|x| x.parse().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |x| x.get()));
    let start = std::time::Instant::now();
    let dead = game::play(&alg, pebbles, threads);
    let verdict = if dead.is_some() { "refuted" } else { "survived" };
    println!("{s},{n},{index} {pebbles} {verdict} {:.0}", start.elapsed().as_secs_f64());
    if let Some(dead) = dead {
        let rounds = dead.iter().map(|d| d.round).max().unwrap_or(0);
        let mut by_n = [0usize; 10];
        for d in &dead {
            by_n[d.n] += 1;
        }
        eprintln!("dead classes: {} in {rounds} rounds, by points {:?}", dead.len(), &by_n[1..pebbles]);
        let Cert::Chunks { automorphisms, sizes, lemmas } = certificate(&alg, pebbles - 1, &dead) else { unreachable!() };
        let mut by_points = [0usize; 10];
        for l in &lemmas {
            by_points[l.net.len()] += 1;
        }
        eprintln!(
            "certificate: {} lemmas in {} chunks, by points {:?}, {:.0} s",
            lemmas.len(),
            sizes.len(),
            &by_points[1..pebbles],
            start.elapsed().as_secs_f64()
        );
        if let Some(out) = out {
            let auts: Vec<String> = automorphisms
                .iter()
                .map(|a| format!("[{}]", a.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")))
                .collect();
            let text = format!(
                "{{\"symm\": {s}, \"nsymm\": {n}, \"index\": {index}, \"kind\": \"chunks\", \"pebbles\": {pebbles}, \
                 \"certificate\": {{\"automorphisms\": [{}], \"sizes\": [{}], \"lemmas\": [\n{}\n]}}}}\n",
                auts.join(", "),
                sizes.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "),
                lemmas.iter().map(crate::catalog::lemma_json).collect::<Vec<_>>().join(",\n")
            );
            std::fs::write(&out, text).unwrap();
        }
    }
}
