//! What the literature says about the representability of the algebras of the catalog.
//!
//! `certgen literature [catalog.json] [literature.json]` fills in the `literature` and `reference`
//! fields of `catalog.json` from `literature.json`, which has the citations (`references`, by
//! key) and a list of `sources`. A source has a `status` and the key of its `reference`, and is
//! either a statement about one algebra or a rule that settles every algebra with a property.
//!
//! A statement about one algebra describes it as the source does: the symmetric diversity atoms
//! (`symm`), one atom of each pair of nonsymmetric atoms (`nsymm`), and either the diversity
//! cycles that are `forbidden` or the `cycles` that are present, in the notation of the catalog.
//! The algebra is found in the catalog by isomorphism. `label` is the name of the algebra in the
//! source, and `index` is its position in the catalog, which is checked.
//!
//! A statement about several algebras, taken from a table or a list of the source, gives the
//! `type` as the numbers of symmetric atoms and of pairs of nonsymmetric atoms, and the positions
//! of the `algebras` in the catalog.
//!
//! The rules are:
//!
//! * `"equations"`: some assignment of diversity atoms fails one of the equations (J), (L), (M)
//!   of Maddux, which hold in every representable relation algebra. With `t`, `u`, ... ranging
//!   over elements and `x~` the converse of `x`, they are
//!   (J) if `t <= u;v . w;x` and `u~;w . v;x~ <= y;z` then `t <= (u;y . w;z~);(y~;v . z;x)`,
//!   (L) if `t <= u;v . w;x . y;z` then `t <= u;(u~;w . v;x~ . (u~;y . v;z~);(y~;w . z;x~));x`,
//!   (M) `p . (q . r;s);(u . v;w) <= r;((r~;p . s;u);w~ . s;v . r~;(p;w~ . q;v));w`.
//! * `"flexible-atom"`: some diversity atom `f` has `f <= x;y` for all diversity atoms `x`, `y`.
//! * `"subalgebra"`: some proper subalgebra, which is an algebra of the catalog with fewer atoms,
//!   is non-representable there. A representation of an algebra restricts to its subalgebras.
//! * `"extension"` and `"extension-of-non-representable"`: the algebra is an extension `A[B]` in
//!   the sense of Comer. Its diversity atoms are those of two algebras `A` and `B` with fewer
//!   atoms, and its diversity cycles are those of `A`, those of `B`, and the cycles `xyy` with
//!   `x` in `A` and `y` in `B`, so that `x;y = y`. The first rule applies when `A` and `B` are
//!   both representable in the catalog, and the second when one of them is non-representable.
//!
//! An algebra gets the status and the reference of the first source that applies to it, and all
//! the sources that apply to it must agree. An algebra to which none applies is `"not-found"`.
//! The algebras whose status has no `reference` are those with at most four atoms, whose status
//! is taken from Jipsen's list: they are left as they are, and must agree with the sources that
//! apply to them.

use crate::catalog::{automorphisms, Algebra, Catalog, Literature};
use serde::Deserialize;
use std::collections::HashMap;
use std::path::{Path, PathBuf};

pub fn default_path() -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/literature.json"))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sources {
    #[serde(with = "crate::catalog::references")]
    references: Vec<(String, String)>,
    sources: Vec<Source>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Source {
    status: Literature,
    reference: String,
    #[serde(default)]
    rule: Option<String>,
    #[serde(default)]
    label: Option<String>,
    #[serde(default)]
    index: Option<usize>,
    #[serde(default)]
    symm: Vec<String>,
    #[serde(default)]
    nsymm: Vec<String>,
    #[serde(default)]
    forbidden: Option<Vec<String>>,
    #[serde(default)]
    cycles: Option<Vec<String>>,
    #[serde(default, rename = "type")]
    ty: Option<[usize; 2]>,
    #[serde(default)]
    algebras: Option<Vec<usize>>,
    /// A remark on how the source states it.
    #[serde(default, rename = "note")]
    _note: Option<String>,
}

/// The products of atoms, and of sets of atoms, as bit masks.
struct Products {
    k: usize,
    conv: Vec<usize>,
    at: Vec<Vec<u32>>,
}

impl Products {
    fn new(alg: &Algebra) -> Products {
        let k = alg.k;
        let at = (0..k)
            .map(|a| (0..k).map(|b| (0..k).filter(|&c| alg.ok(a, b, c)).fold(0, |m, c| m | 1 << c)).collect())
            .collect();
        Products { k, conv: alg.conv.clone(), at }
    }

    fn comp(&self, x: u32, y: u32) -> u32 {
        let mut out = 0;
        for a in (0..self.k).filter(|&a| x >> a & 1 == 1) {
            for b in (0..self.k).filter(|&b| y >> b & 1 == 1) {
                out |= self.at[a][b];
            }
        }
        out
    }

    /// Whether some assignment of diversity atoms fails (J), (L) and (M) respectively.
    fn fails_equations(&self) -> [bool; 3] {
        let (k, c, at) = (self.k, &self.conv, &self.at);
        let mut fails = [false; 3];
        for t in 1..k {
            let pairs: Vec<(usize, usize)> =
                (1..k).flat_map(|u| (1..k).map(move |v| (u, v))).filter(|&(u, v)| at[u][v] >> t & 1 == 1).collect();
            for &(u, v) in &pairs {
                for &(w, x) in &pairs {
                    let meet = at[c[u]][w] & at[v][c[x]];
                    for y in 1..k {
                        for z in 1..k {
                            if meet & !at[y][z] == 0 {
                                let rhs = self.comp(at[u][y] & at[w][c[z]], at[c[y]][v] & at[z][x]);
                                fails[0] |= rhs >> t & 1 == 0;
                            }
                        }
                    }
                    for &(y, z) in &pairs {
                        let inner = meet & self.comp(at[c[u]][y] & at[v][c[z]], at[c[y]][w] & at[z][c[x]]);
                        let rhs = self.comp(self.comp(1 << u, inner), 1 << x);
                        fails[1] |= rhs >> t & 1 == 0;
                    }
                }
            }
        }
        for p in 1..k {
            for q in 1..k {
                for u in (1..k).filter(|&u| at[q][u] >> p & 1 == 1) {
                    for r in 1..k {
                        for s in (1..k).filter(|&s| at[r][s] >> q & 1 == 1) {
                            for v in 1..k {
                                for w in (1..k).filter(|&w| at[v][w] >> u & 1 == 1) {
                                    let inner = self.comp(at[c[r]][p] & at[s][u], 1 << c[w])
                                        & at[s][v]
                                        & self.comp(1 << c[r], at[p][c[w]] & at[q][v]);
                                    let rhs = self.comp(self.comp(1 << r, inner), 1 << w);
                                    fails[2] |= rhs >> p & 1 == 0;
                                }
                            }
                        }
                    }
                }
            }
        }
        fails
    }

    fn has_flexible_atom(&self) -> bool {
        (1..self.k).any(|f| (1..self.k).all(|x| (1..self.k).all(|y| self.at[x][y] >> f & 1 == 1)))
    }
}

/// The least image of the cycles of an algebra under the permutations of its atoms.
pub fn canonical(alg: &Algebra, perms: &[Vec<usize>]) -> Vec<(usize, usize, usize)> {
    let triples = alg.triples();
    perms
        .iter()
        .map(|f| {
            let mut image: Vec<_> = triples.iter().map(|&(r, u, t)| (f[r], f[u], f[t])).collect();
            image.sort();
            image
        })
        .min()
        .unwrap()
}

/// The partitions of `items` into blocks.
fn partitions(items: &[usize]) -> Vec<Vec<Vec<usize>>> {
    let Some((&first, rest)) = items.split_first() else { return vec![Vec::new()] };
    let mut out = Vec::new();
    for p in partitions(rest) {
        for i in 0..p.len() {
            let mut q = p.clone();
            q[i].insert(0, first);
            out.push(q);
        }
        let mut q = p;
        q.insert(0, vec![first]);
        out.push(q);
    }
    out
}

/// The proper subalgebras of an integral algebra, each as an algebra whose atoms are blocks of
/// atoms, with its numbers of symmetric atoms and of pairs of nonsymmetric atoms, and with the
/// atom of the subalgebra that each atom is below.
pub fn subalgebras(alg: &Algebra) -> Vec<(usize, usize, Algebra, Vec<usize>)> {
    let k = alg.k;
    let diversity: Vec<usize> = (1..k).collect();
    let mut out = Vec::new();
    for blocks in partitions(&diversity) {
        if blocks.len() == diversity.len() {
            continue;
        }
        let block_of = |x: usize| blocks.iter().position(|b| b.contains(&x)).unwrap();
        // the blocks are closed under converse
        let conv: Vec<usize> = blocks.iter().map(|b| block_of(alg.conv[b[0]])).collect();
        if blocks.iter().zip(&conv).any(|(b, &c)| b.iter().any(|&x| block_of(alg.conv[x]) != c)) {
            continue;
        }
        // the product of two blocks is a union of blocks
        let m = blocks.len();
        let below = |x: usize, y: usize, z: usize| {
            let hits = blocks[z]
                .iter()
                .filter(|&&c| blocks[x].iter().any(|&a| blocks[y].iter().any(|&b| alg.ok(a, b, c))))
                .count();
            (hits > 0, hits == blocks[z].len())
        };
        let triples: Vec<(usize, usize, usize)> =
            (0..m).flat_map(|x| (0..m).flat_map(move |y| (0..m).map(move |z| (x, y, z)))).collect();
        if triples.iter().any(|&(x, y, z)| below(x, y, z) == (true, false)) {
            continue;
        }
        // name the blocks as the atoms of an algebra of the catalog
        let symm: Vec<usize> = (0..m).filter(|&x| conv[x] == x).collect();
        let pairs: Vec<usize> = (0..m).filter(|&x| conv[x] > x).collect();
        let mut names = vec![String::new(); m];
        for (i, &x) in symm.iter().enumerate() {
            names[x] = ((b'a' + i as u8) as char).to_string();
        }
        for (i, &x) in pairs.iter().enumerate() {
            names[x] = ((b'p' + i as u8) as char).to_string();
            names[conv[x]] = format!("{}~", names[x]);
        }
        let cycles: Vec<String> = triples
            .iter()
            .filter(|&&(x, y, z)| below(x, y, z).1)
            .map(|&(x, y, z)| format!("{}{}{}", names[x], names[y], names[z]))
            .collect();
        let symm_names: Vec<String> = symm.iter().map(|&x| names[x].clone()).collect();
        let pair_names: Vec<String> = pairs.iter().map(|&x| names[x].clone()).collect();
        let sub = Algebra::new(&symm_names, &pair_names, &cycles);
        let map: Vec<usize> = (0..k)
            .map(|x| if x == 0 { 0 } else { sub.names.iter().position(|y| *y == names[block_of(x)]).unwrap() })
            .collect();
        out.push((symm.len(), pairs.len(), sub, map));
    }
    out
}

/// A part of an extension: its numbers of symmetric atoms and of pairs of nonsymmetric atoms, the
/// algebra, and the atom of the extension that each of its atoms is.
pub type Part = (usize, usize, Algebra, Vec<usize>);

/// The algebra on some of the diversity atoms of an algebra, with its cycles among them.
fn restriction(alg: &Algebra, atoms: &[usize]) -> Part {
    let symm: Vec<usize> = atoms.iter().copied().filter(|&x| alg.conv[x] == x).collect();
    let pairs: Vec<usize> = atoms.iter().copied().filter(|&x| alg.conv[x] > x).collect();
    let mut names = vec![String::new(); alg.k];
    for (i, &x) in symm.iter().enumerate() {
        names[x] = ((b'a' + i as u8) as char).to_string();
    }
    for (i, &x) in pairs.iter().enumerate() {
        names[x] = ((b'p' + i as u8) as char).to_string();
        names[alg.conv[x]] = format!("{}~", names[x]);
    }
    let mut cycles = Vec::new();
    for &x in atoms {
        for &y in atoms {
            for &z in atoms {
                if alg.ok(x, y, z) {
                    cycles.push(format!("{}{}{}", names[x], names[y], names[z]));
                }
            }
        }
    }
    let symm_names: Vec<String> = symm.iter().map(|&x| names[x].clone()).collect();
    let pair_names: Vec<String> = pairs.iter().map(|&x| names[x].clone()).collect();
    let part = Algebra::new(&symm_names, &pair_names, &cycles);
    let atoms: Vec<usize> =
        part.names.iter().map(|name| names.iter().position(|y| y == name).unwrap_or(0)).collect();
    (symm.len(), pairs.len(), part, atoms)
}

/// The ways in which an algebra is an extension `A[B]`: the algebras `A` and `B`.
pub fn extensions(alg: &Algebra) -> Vec<[Part; 2]> {
    let k = alg.k;
    let mut out = Vec::new();
    for subset in 1u32..(1 << (k - 1)) - 1 {
        let inside = |x: usize| subset >> (x - 1) & 1 == 1;
        if (1..k).any(|x| inside(x) != inside(alg.conv[x])) {
            continue;
        }
        let xs: Vec<usize> = (1..k).filter(|&x| inside(x)).collect();
        let ys: Vec<usize> = (1..k).filter(|&x| !inside(x)).collect();
        // the mixed cycles are exactly the cycles `xyy`
        let mixed: Vec<String> = xs
            .iter()
            .flat_map(|&x| ys.iter().map(move |&y| format!("{}{}{}", alg.names[x], alg.names[y], alg.names[y])))
            .collect();
        let symm: Vec<String> = (1..k).filter(|&x| alg.conv[x] == x).map(|x| alg.names[x].clone()).collect();
        let nsymm: Vec<String> = (1..k).filter(|&x| alg.conv[x] > x).map(|x| alg.names[x].clone()).collect();
        let expected = Algebra::new(&symm, &nsymm, &mixed);
        let fits = (1..k).all(|p| {
            (1..k).all(|q| {
                (1..k).all(|r| {
                    let sides = [inside(p), inside(q), inside(r)];
                    sides == [true; 3] || sides == [false; 3] || alg.ok(p, q, r) == expected.ok(p, q, r)
                })
            })
        });
        if fits {
            out.push([restriction(alg, &xs), restriction(alg, &ys)]);
        }
    }
    out
}

/// The diversity cycles that are not among the Peircean transforms of the given ones.
fn complement(symm: &[String], nsymm: &[String], forbidden: &[String]) -> Vec<String> {
    let out = Algebra::new(symm, nsymm, forbidden);
    let mut cycles = Vec::new();
    for a in 1..out.k {
        for b in 1..out.k {
            for c in 1..out.k {
                if !out.ok(a, b, c) {
                    cycles.push(format!("{}{}{}", out.names[a], out.names[b], out.names[c]));
                }
            }
        }
    }
    cycles
}

pub fn run(catalog_path: &Path, sources_path: &Path) {
    let text = std::fs::read_to_string(sources_path)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", sources_path.display()));
    let data: Sources =
        serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", sources_path.display()));
    for source in &data.sources {
        assert!(
            data.references.iter().any(|(key, _)| *key == source.reference),
            "unknown reference {}",
            source.reference
        );
        match &source.rule {
            Some(rule) => assert!(
                ["equations", "flexible-atom", "subalgebra", "extension", "extension-of-non-representable"]
                    .contains(&rule.as_str()),
                "unknown rule {rule}"
            ),
            None => {
                let given = [source.forbidden.is_some(), source.cycles.is_some(), source.algebras.is_some()];
                assert!(
                    given.iter().filter(|&&x| x).count() == 1,
                    "a statement needs exactly one of `forbidden`, `cycles` and `algebras`"
                );
                assert!(source.algebras.is_some() == source.ty.is_some(), "`type` goes with `algebras`");
            }
        }
    }
    let mut catalog = Catalog::load(catalog_path);
    let mut used = vec![false; data.sources.len()];
    // the status of the algebras of the types that are done, by type and canonical form
    let mut done: HashMap<(usize, usize), HashMap<Vec<(usize, usize, usize)>, Literature>> = HashMap::new();
    for entry in &mut catalog.types {
        let (s, n) = (entry.symm.len(), entry.nsymm.len());
        let perms = automorphisms(s, n);
        let algebras: Vec<Algebra> =
            entry.algebras.iter().map(|alg| Algebra::new(&entry.symm, &entry.nsymm, &alg.cycles)).collect();
        let index: HashMap<_, usize> =
            algebras.iter().enumerate().map(|(i, alg)| (canonical(alg, &perms), i)).collect();
        // the sources that apply to each algebra, in order
        let mut applies: Vec<Vec<usize>> = vec![Vec::new(); algebras.len()];
        let products: Vec<Products> = algebras.iter().map(Products::new).collect();
        for (j, source) in data.sources.iter().enumerate() {
            match source.rule.as_deref() {
                Some("equations") => {
                    for (i, p) in products.iter().enumerate() {
                        if p.fails_equations().contains(&true) {
                            applies[i].push(j);
                        }
                    }
                }
                Some("flexible-atom") => {
                    for (i, p) in products.iter().enumerate() {
                        if p.has_flexible_atom() {
                            applies[i].push(j);
                        }
                    }
                }
                Some(rule @ ("extension" | "extension-of-non-representable")) => {
                    let status_of = |(s2, n2, part, _): &Part| {
                        let statuses = done
                            .get(&(*s2, *n2))
                            .unwrap_or_else(|| panic!("the type ({s2}, {n2}) comes later in the catalog"));
                        *statuses
                            .get(&canonical(part, &automorphisms(*s2, *n2)))
                            .expect("a part of an extension is not in the catalog")
                    };
                    for (i, alg) in algebras.iter().enumerate() {
                        let applies_here = extensions(alg).iter().any(|parts| {
                            let statuses = [status_of(&parts[0]), status_of(&parts[1])];
                            if rule == "extension" {
                                statuses == [Literature::Representable; 2]
                            } else {
                                statuses.contains(&Literature::NonRepresentable)
                            }
                        });
                        if applies_here {
                            applies[i].push(j);
                        }
                    }
                }
                Some(_) => {
                    for (i, alg) in algebras.iter().enumerate() {
                        let bad = subalgebras(alg).iter().any(|(s2, n2, sub, _)| {
                            let statuses = done
                                .get(&(*s2, *n2))
                                .unwrap_or_else(|| panic!("the type ({s2}, {n2}) comes later in the catalog"));
                            let status = statuses
                                .get(&canonical(sub, &automorphisms(*s2, *n2)))
                                .expect("a subalgebra is not in the catalog");
                            *status == Literature::NonRepresentable
                        });
                        if bad {
                            applies[i].push(j);
                        }
                    }
                }
                None => {
                    let name = source.label.as_deref().unwrap_or("a statement");
                    if let (Some(ty), Some(list)) = (source.ty, &source.algebras) {
                        if ty == [s, n] {
                            for &number in list {
                                assert!(
                                    (1..=algebras.len()).contains(&number),
                                    "{name}: type ({s}, {n}) has no algebra {number}"
                                );
                                applies[number - 1].push(j);
                            }
                            used[j] = true;
                        }
                        continue;
                    }
                    if (source.symm.len(), source.nsymm.len()) != (s, n) {
                        continue;
                    }
                    let cycles = match (&source.forbidden, &source.cycles) {
                        (Some(forbidden), _) => complement(&source.symm, &source.nsymm, forbidden),
                        (None, Some(cycles)) => cycles.clone(),
                        (None, None) => unreachable!(),
                    };
                    let alg = Algebra::new(&source.symm, &source.nsymm, &cycles);
                    let i = *index
                        .get(&canonical(&alg, &perms))
                        .unwrap_or_else(|| panic!("the algebra of {name} is not in the catalog"));
                    if let Some(expected) = source.index {
                        assert!(expected == i + 1, "{name} is algebra {} of its type, not {expected}", i + 1);
                    }
                    used[j] = true;
                    applies[i].push(j);
                }
            }
        }
        let mut tally: Vec<(&'static str, usize)> = Vec::new();
        for (i, alg) in entry.algebras.iter_mut().enumerate() {
            let place = format!("algebra {} of type ({s}, {n})", i + 1);
            for pair in applies[i].windows(2) {
                let (a, b) = (&data.sources[pair[0]], &data.sources[pair[1]]);
                assert!(
                    a.status == b.status,
                    "{place}: {} says \"{}\" and {} says \"{}\"",
                    a.reference,
                    a.status.as_str(),
                    b.reference,
                    b.status.as_str()
                );
            }
            let first = applies[i].first().map(|&j| &data.sources[j]);
            if alg.reference.is_none() && alg.literature != Literature::NotFound {
                if let Some(source) = first {
                    assert!(
                        source.status == alg.literature,
                        "{place} is \"{}\", and {} says \"{}\"",
                        alg.literature.as_str(),
                        source.reference,
                        source.status.as_str()
                    );
                }
            } else {
                alg.literature = first.map_or(Literature::NotFound, |source| source.status);
                alg.reference = first.map(|source| source.reference.clone());
            }
            match tally.iter_mut().find(|(status, _)| *status == alg.literature.as_str()) {
                Some((_, count)) => *count += 1,
                None => tally.push((alg.literature.as_str(), 1)),
            }
        }
        done.insert(
            (s, n),
            index.iter().map(|(key, &i)| (key.clone(), entry.algebras[i].literature)).collect(),
        );
        tally.sort();
        let summary: Vec<String> = tally.iter().map(|(status, count)| format!("{count} {status}")).collect();
        println!("type ({s}, {n}): {}", summary.join(", "));
    }
    for (j, source) in data.sources.iter().enumerate() {
        assert!(
            source.rule.is_some() || used[j],
            "no type of the catalog has the atoms of {}",
            source.label.as_deref().unwrap_or("a statement")
        );
    }
    catalog.references = data
        .references
        .into_iter()
        .filter(|(key, _)| {
            catalog.types.iter().any(|t| t.algebras.iter().any(|a| a.reference.as_deref() == Some(key.as_str())))
        })
        .collect();
    catalog.dump(catalog_path);
}
