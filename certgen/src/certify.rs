//! Search for certificates of representability or non-representability of the algebras of the
//! catalog.
//!
//! `certgen certify [--redo] [catalog.json]` stores a certificate in the catalog for every algebra
//! that has none yet. `--redo` first discards the certificates already in the file, except those
//! of the algebras with a field `pebbles`, whose search takes long: these are discarded by
//! `--redo-all`. The search
//! goes in the direction that the literature gives: a certificate of representability for an
//! algebra that is representable, and of non-representability for one that is not. For an algebra
//! that the literature does not settle it goes in both directions, representability first. An algebra for which nothing
//! is found is reported and left without a certificate. The searches run in parallel, on
//! `CERTGEN_THREADS` threads when that variable is set, and the result does not depend on their
//! number. The following are tried in order.
//!
//! * `table`: a representation on a finite set, found as a colouring of a group. Row `i`,
//!   column `j` of the table is the atom that holds between the points `i` and `j`. The groups of
//!   order at most 24 are tried first. When the other certificates of representability also fail,
//!   the abelian groups of order 25 to 48 are tried, and then the integers modulo a prime below
//!   100 with Comer's construction, where the atoms are unions of cosets of a subgroup of the
//!   units, and last the association schemes of `schemes.json`, a file next to the catalog with
//!   schemes from the classification of Hanaki and Miyamoto: the `group` of such a table is
//!   `AS(order, number)`.
//! * `strategy`: a local strategy, which gives a representation on a countable set. To witness a
//!   cycle `(a, b, c)` on an edge `i -> j` labelled `c`, a new point `z` is added, and for every
//!   other point `y` the label of `z -> y` depends only on the labels `p` of `i -> y` and `q` of
//!   `y -> j`. Row `(c * k + a) * k + b`, column `p * k + q` of the strategy holds that label.
//! * `refinement`: an atom structure with more atoms that has a local strategy, with a map of its
//!   atoms onto the atoms of the algebra under which its networks become networks of the algebra.
//!   The refinements that are tried describe pairs of points of a dense linear order whose points
//!   are divided into classes, or of a dense subset of a circle. `symm`, `nsymm` and `cycles` give
//!   the refinement in the format of the catalog, `map` lists the images of its atoms, and `rows`
//!   is its local strategy.
//! * `valuation`: a representation on the sequences of digits modulo `base`, indexed by the
//!   integers, that vanish below some index. The atom of a pair of sequences that first differ at
//!   the index `n` is in row `n % period` of `rows`, in the column of the digit of the difference
//!   at `n`.
//! * `extension`: the algebra is the extension `A[B]`, in the sense of Comer, of two algebras of
//!   the catalog with fewer atoms that have a certificate of representability. `first` and
//!   `second` are `A` and `B`, each as its number of symmetric atoms, its number of pairs of
//!   nonsymmetric atoms and its position in its type, and `first_atoms` and `second_atoms` list
//!   the atom of the algebra that each of their atoms is. This is tried after `valuation` and
//!   before the larger tables.
//! * `tree`: a tree of tables, which gives a representation on the sequences of digits below the
//!   number of rows, indexed by the integers, with finite support: the points are the branches of
//!   a tree. The atom of two sequences is the entry of the table `rows` at their digits at the
//!   first index where they differ. The tables with at most 10 digits are found with a SAT
//!   solver. This and the next two are tried after all the tables.
//! * `node`: a tree of tables on its nodes. The points are the nodes of a tree with levels in the
//!   rational numbers, and the last row and column of `rows` stand for the end of a node: the atom
//!   of a node and a node below it is the entry at the end of the first and the digit of the
//!   second there. This covers algebras in which an atom is a dense tree order. The tables with
//!   at most 8 digits are found with a SAT solver.
//! * `level`: a tree of tables with levels. The points are nodes of a tree with levels in the
//!   rational numbers, no two of them with the same level, and the atom of two nodes also depends
//!   on which of them has the larger level. A row of `rows` has two entries for each column: the
//!   atom of a pair whose second node has the smaller level, and then the atom of a pair whose
//!   first node has the smaller level, with `0` for a combination that does not occur. The last
//!   row and column stand for the end of a node. The tables with at most 5 digits are found with
//!   a SAT solver.
//! * `circle`: a tree of circles, which is a tree of tables with infinitely many digits: the
//!   digits are the points of a dense subset of a circle whose circumference is the length of
//!   `atoms`, and the atom of two digits is the entry of `atoms` at the integer part of their
//!   clockwise distance. The circles with at most 12 sectors are tried.
//! * `model`: a model that a Lean file gives for this one algebra, by its `name`. The only one is
//!   `weighted-tree`, the model of `Solution/Theory/WeightedTree.lean` for the algebra number 32
//!   of type ⟨1, 0, 2⟩, which has no table of the three kinds above: the nodes have infinitely
//!   many children, and the depth below a child is weighted by a power of two.
//! * `subalgebra`: a proof that there is no representation, by a subalgebra with fewer atoms
//!   that has a certificate of non-representability: `symm`, `nsymm` and `index` give that
//!   algebra, and `map` lists the atom of it that each atom is below. This is tried before the
//!   refutations.
//! * `refutation`: a proof that there is no representation. Starting from a single point, each
//!   step `[i, j, a, b]` names a cycle `(a, b, c)` on the edge `i -> j` of the current network,
//!   which must be witnessed by a new point, and continues with each consistent way of labelling
//!   the edges to that point, in lexicographic order. A step `[t]` removes the point `t` from the
//!   current network.
//! * `lemmas`: a longer proof that there is no representation, as a list of networks that occur in
//!   no representation. Each lemma has the table `net` of its labels, a `cycle` `[i, j, a, b]` to
//!   witness, and in `by`, for each consistent way of labelling the edges to the witness, in
//!   lexicographic order, `[e, x0, x1, ...]`: the points `x0, x1, ...` of the extended network form
//!   a copy of the network of the earlier lemma number `e`. The last lemma is the network on a
//!   single point. The points of each network are numbered so that the edge to witness comes
//!   first, which shortens the enumeration of the extensions in the Lean checker.
//! * `chunks`: a refutation by lemmas with networks of seven points, for an algebra with
//!   `"pebbles": 8`. It is found by the game of `game.rs`, which keeps the networks of seven
//!   points as a list of isomorphism classes, and `pebbles.rs` chooses the cycle of every lemma
//!   so that the refutation is short. The lemmas are checked in chunks by separate Lean theorems:
//!   `sizes` are the numbers of lemmas of the chunks. An entry `[e, u, x0, x1, ...]` of `by` is
//!   the lemma number `e` of the whole list, which is in an earlier chunk, the number `u` of an
//!   automorphism of the atoms in `automorphisms`, and the points of the extended network that
//!   form a copy of the image of the network of that lemma under the automorphism.
//!
//! The `lean` field of an algebra follows from its certificate, and a certificate that contradicts
//! the `literature` field is reported.
//!
//! Atoms are numbered as in the Lean development: `0` is the identity atom, followed by the
//! symmetric atoms, followed by the nonsymmetric atoms, each directly followed by its converse.
//! `k` is the number of atoms. The certificates are checked in Lean by
//! `Solution/Theory/FiniteRep.lean`, `Solution/Theory/Strategy.lean`,
//! `Solution/Theory/Refinement.lean`, `Solution/Theory/Valuation.lean`,
//! `Solution/Theory/TreeTable.lean`, `Solution/Theory/NodeTable.lean`,
//! `Solution/Theory/LevelTable.lean`, `Solution/Theory/CircleTable.lean`,
//! `Solution/Theory/WeightedTree.lean`,
//! `Solution/Theory/Extension.lean`, `Solution/Theory/Refutation.lean` and
//! `Solution/Theory/Chunks.lean`.

use crate::catalog::{automorphisms, permutations, Algebra, Catalog, Cert, Lemma, Literature, Status};
use crate::literature::{canonical as canonical_cycles, extensions, subalgebras, Part};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::rc::Rc;

fn digits(row: &[usize]) -> String {
    row.iter().map(|x| x.to_string()).collect()
}

// -------------------------------------------------------------------------------------------
// Finite representations from colourings of groups

type Table = Vec<Vec<usize>>;

fn gcd(a: usize, b: usize) -> usize {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn cyclic(n: usize) -> Table {
    (0..n).map(|i| (0..n).map(|j| (i + j) % n).collect()).collect()
}

fn product(t1: &Table, t2: &Table) -> Table {
    let (n1, n2) = (t1.len(), t2.len());
    (0..n1 * n2)
        .map(|i| (0..n1 * n2).map(|j| t1[i / n2][j / n2] * n2 + t2[i % n2][j % n2]).collect())
        .collect()
}

fn dihedral(n: usize) -> Table {
    let mul = |x: usize, y: usize| {
        let (i, j, k, l) = (x / 2, x % 2, y / 2, y % 2);
        2 * ((if j == 0 { i + k } else { i + n - k }) % n) + (j ^ l)
    };
    (0..2 * n).map(|x| (0..2 * n).map(|y| mul(x, y)).collect()).collect()
}

/// The semidirect product of `Z_n` by `Z_m`, which acts by multiplication by `u`.
fn semidirect(n: usize, m: usize, u: usize) -> Table {
    let pow = |b: usize| (0..b).fold(1, |acc, _| acc * u % n);
    assert!(pow(m) == 1);
    let mul = |x: usize, y: usize| {
        let (a, b, c, d) = (x / m, x % m, y / m, y % m);
        ((a + pow(b) * c) % n) * m + (b + d) % m
    };
    (0..n * m).map(|x| (0..n * m).map(|y| mul(x, y)).collect()).collect()
}

fn quaternion() -> Table {
    let mul = |x: usize, y: usize| {
        let (a, b, c, d) = ((x / 2) as i64, x % 2, (y / 2) as i64, y % 2);
        let (mut e, mut f) = (if b == 0 { a + c } else { a - c }, b + d);
        if f == 2 {
            e += 2;
            f = 0;
        }
        e.rem_euclid(4) as usize * 2 + f
    };
    (0..8).map(|x| (0..8).map(|y| mul(x, y)).collect()).collect()
}

/// Multiplication tables of some groups of order at most `bound`, smallest first.
fn groups(bound: usize) -> Vec<(String, Table)> {
    let mut out: Vec<(String, Table)> = (1..=bound).map(|n| (format!("Z{n}"), cyclic(n))).collect();
    for a in 2..=bound {
        for b in 2..=a {
            if a * b <= bound && gcd(a, b) > 1 {
                out.push((format!("Z{a}xZ{b}"), product(&cyclic(a), &cyclic(b))));
            }
        }
    }
    for (a, b, c) in [(2, 2, 2), (4, 2, 2), (3, 3, 2), (6, 2, 2)] {
        if a * b * c <= bound {
            out.push((format!("Z{a}xZ{b}xZ{c}"), product(&product(&cyclic(a), &cyclic(b)), &cyclic(c))));
        }
    }
    if bound >= 16 {
        let z22 = product(&cyclic(2), &cyclic(2));
        out.push(("Z2xZ2xZ2xZ2".to_string(), product(&z22, &z22)));
    }
    for n in 3..=bound / 2 {
        out.push((format!("D{}", 2 * n), dihedral(n)));
    }
    if bound >= 8 {
        out.push(("Q8".to_string(), quaternion()));
    }
    for (n, m, u) in [(7, 3, 2), (5, 4, 2), (9, 3, 4), (3, 4, 2), (4, 4, 3)] {
        if n * m <= bound {
            out.push((format!("Z{n}:Z{m}"), semidirect(n, m, u)));
        }
    }
    out.sort_by_key(|g| g.1.len());
    out
}

/// A search for a colouring `f` of a group such that `(x, y) -> f(x^-1 y)` is a representation.
struct Colouring<'a> {
    alg: &'a Algebra,
    tab: &'a Table,
    inv: Vec<usize>,
    order: Vec<usize>,
    f: Vec<Option<usize>>,
    nodes: usize,
    limit: usize,
}

impl Colouring<'_> {
    fn consistent(&self, g: usize) -> bool {
        let fg = self.f[g].unwrap();
        (1..self.tab.len()).all(|h| {
            let Some(fh) = self.f[h] else { return true };
            self.f[self.tab[g][h]].is_none_or(|x| self.alg.ok(fg, fh, x))
                && self.f[self.tab[h][g]].is_none_or(|x| self.alg.ok(fh, fg, x))
        })
    }

    fn witnessed(&self) -> bool {
        let (n, k) = (self.tab.len(), self.alg.k);
        let f: Vec<usize> = self.f.iter().map(|x| x.unwrap()).collect();
        (0..n).all(|c| {
            let have: HashSet<(usize, usize)> = (0..n).map(|g| (f[g], f[self.tab[self.inv[g]][c]])).collect();
            (0..k).all(|a| (0..k).all(|b| !self.alg.ok(a, b, f[c]) || have.contains(&(a, b))))
        }) && f.iter().collect::<HashSet<_>>().len() == k
    }

    /// `None` when the node limit is reached.
    fn search(&mut self, i: usize) -> Option<bool> {
        self.nodes += 1;
        if self.nodes > self.limit {
            return None;
        }
        if i == self.order.len() {
            return Some(self.witnessed());
        }
        let g = self.order[i];
        let gi = self.inv[g];
        for a in self.alg.div() {
            if g == gi && self.alg.conv[a] != a {
                continue;
            }
            self.f[g] = Some(a);
            self.f[gi] = Some(self.alg.conv[a]);
            if self.consistent(g) && (g == gi || self.consistent(gi)) && self.search(i + 1)? {
                return Some(true);
            }
            self.f[g] = None;
            self.f[gi] = None;
        }
        Some(false)
    }
}

fn is_table(alg: &Algebra, t: &Table) -> bool {
    let n = t.len();
    n > 0
        && (0..n).all(|i| {
            (0..n).all(|j| {
                (t[i][j] == 0) == (i == j)
                    && (0..n).all(|z| alg.ok(t[i][z], t[z][j], t[i][j]))
                    && (0..alg.k).all(|a| {
                        (0..alg.k).all(|b| {
                            !alg.ok(a, b, t[i][j]) || (0..n).any(|z| t[i][z] == a && t[z][j] == b)
                        })
                    })
            })
        })
}

fn find_table(alg: &Algebra) -> Option<Cert> {
    for (name, tab) in groups(24) {
        let n = tab.len();
        if n < alg.k {
            continue;
        }
        let inv: Vec<usize> = (0..n).map(|g| tab[g].iter().position(|&x| x == 0).unwrap()).collect();
        let order = (1..n).filter(|&g| g <= inv[g]).collect();
        let mut f = vec![None; n];
        f[0] = Some(0);
        let mut search = Colouring { alg, tab: &tab, inv, order, f, nodes: 0, limit: 300000 };
        if search.search(0) == Some(true) {
            let f: Vec<usize> = search.f.iter().map(|x| x.unwrap()).collect();
            let table: Table =
                (0..n).map(|i| (0..n).map(|j| f[tab[search.inv[i]][j]]).collect()).collect();
            assert!(is_table(alg, &table));
            return Some(Cert::Table { group: name, rows: table.iter().map(|r| digits(r)).collect() });
        }
    }
    None
}

/// The table of the colouring `f` of a group.
fn table_of(tab: &Table, f: &[usize]) -> Table {
    let n = tab.len();
    let inv: Vec<usize> = (0..n).map(|g| tab[g].iter().position(|&x| x == 0).unwrap()).collect();
    (0..n).map(|i| (0..n).map(|j| f[tab[inv[i]][j]]).collect()).collect()
}

/// A colouring of the integers modulo a prime `p` by unions of the cosets of the subgroup of
/// index `m` of the units, as in Comer's construction.
fn find_cyclotomic(alg: &Algebra, p: usize, m: usize) -> Option<Vec<usize>> {
    // a generator of the units, and the coset of each unit
    let order = |g: usize| {
        let (mut x, mut e) = (g, 1);
        while x != 1 {
            x = x * g % p;
            e += 1;
        }
        e
    };
    let g = (2..p).find(|&g| order(g) == p - 1)?;
    let mut coset = vec![0; p];
    let mut x = 1;
    for e in 0..p - 1 {
        coset[x] = e % m;
        x = x * g % p;
    }
    // `meets[i][j]`: the sum of the cosets `0` and `i` meets the coset `j`
    let mut meets = vec![vec![false; m]; m];
    for u in (1..p).filter(|&u| coset[u] == 0) {
        for v in 1..p {
            let w = (u + v) % p;
            if w != 0 {
                meets[coset[v]][coset[w]] = true;
            }
        }
    }
    let present = |x: usize, y: usize, z: usize| meets[(y + m - x) % m][(z + m - x) % m];
    let neg = coset[p - 1];
    fn search(
        alg: &Algebra,
        m: usize,
        neg: usize,
        present: &dyn Fn(usize, usize, usize) -> bool,
        f: &mut Vec<usize>,
        nodes: &mut usize,
    ) -> bool {
        *nodes += 1;
        if *nodes > 2_000_000 {
            return false;
        }
        let i = f.len();
        if i == m {
            let k = alg.k;
            return (0..m).all(|z| {
                (1..k).all(|a| {
                    (1..k).all(|b| {
                        !alg.ok(a, b, f[z]) || (0..m).any(|x| (0..m).any(|y| f[x] == a && f[y] == b && present(x, y, z)))
                    })
                })
            }) && (0..m).all(|x| alg.ok(f[x], alg.conv[f[x]], 0))
                && (1..k).all(|a| f.contains(&a));
        }
        for a in alg.div() {
            let j = (i + neg) % m;
            if (j < i && f[j] != alg.conv[a]) || (j == i && alg.conv[a] != a) {
                continue;
            }
            f.push(a);
            let fine = (0..=i).all(|x| {
                (0..=i).all(|y| (0..=i).all(|z| (x != i && y != i && z != i) || !present(x, y, z) || alg.ok(f[x], f[y], f[z])))
            });
            if fine && search(alg, m, neg, present, f, nodes) {
                return true;
            }
            f.pop();
        }
        false
    }
    let mut f = Vec::new();
    if !search(alg, m, neg, &present, &mut f, &mut 0) {
        return None;
    }
    Some((0..p).map(|x| if x == 0 { 0 } else { f[coset[x]] }).collect())
}

/// A representation on a group of order more than 24: an abelian group of order at most 48, or
/// the integers modulo a prime with Comer's construction.
fn find_large_table(alg: &Algebra) -> Option<Cert> {
    let started = std::time::Instant::now();
    let mut found: Option<(usize, String, Table)> = None;
    'abelian: for n in 25..=48 {
        for a in 1..=n {
            for b in 1..=a {
                if n % (a * b) != 0 || n / (a * b) > b || a % b != 0 || b % (n / (a * b)) != 0 {
                    continue;
                }
                let c = n / (a * b);
                let (name, tab) = match (b, c) {
                    (1, 1) => (format!("Z{a}"), cyclic(a)),
                    (_, 1) => (format!("Z{a}xZ{b}"), product(&cyclic(a), &cyclic(b))),
                    _ => (format!("Z{a}xZ{b}xZ{c}"), product(&product(&cyclic(a), &cyclic(b)), &cyclic(c))),
                };
                let inv: Vec<usize> = (0..n).map(|g| tab[g].iter().position(|&x| x == 0).unwrap()).collect();
                let order = (1..n).filter(|&g| g <= inv[g]).collect();
                let mut f = vec![None; n];
                f[0] = Some(0);
                let mut search = Colouring { alg, tab: &tab, inv, order, f, nodes: 0, limit: 30_000 };
                if search.search(0) == Some(true) {
                    let f: Vec<usize> = search.f.iter().map(|x| x.unwrap()).collect();
                    found = Some((n, name, table_of(&tab, &f)));
                    break 'abelian;
                }
            }
        }
    }
    if std::env::var_os("CERTGEN_TIMES").is_some() {
        eprintln!("large table: abelian groups in {:.1} s", started.elapsed().as_secs_f64());
    }
    let bound = found.as_ref().map_or(100, |x| x.0);
    'primes: for p in (25..bound).filter(|&p| (2..p).all(|d| p % d != 0)) {
        for m in (alg.k - 1..=12).filter(|m| (p - 1) % m == 0) {
            if let Some(f) = find_cyclotomic(alg, p, m) {
                found = Some((p, format!("Z{p}"), table_of(&cyclic(p), &f)));
                break 'primes;
            }
        }
    }
    let (_, group, table) = found?;
    assert!(is_table(alg, &table));
    Some(Cert::Table { group, rows: table.iter().map(|r| digits(r)).collect() })
}

// -------------------------------------------------------------------------------------------
// Local strategies

/// The rows of a local strategy.
fn strategy_rows(alg: &Algebra) -> Option<Vec<String>> {
    let k = alg.k;
    let mut rows = vec![vec![0; k * k]; k * k * k];
    for c in 0..k {
        for a in alg.div() {
            for b in alg.div() {
                if !alg.ok(a, b, c) {
                    continue;
                }
                let sides: Vec<(usize, usize)> = alg
                    .div()
                    .flat_map(|p| alg.div().map(move |q| (p, q)))
                    .filter(|&(p, q)| alg.ok(p, q, c) && (p, q) != (a, b))
                    .collect();
                let compatible = |(p, q): (usize, usize), s: usize, (p2, q2): (usize, usize), s2: usize| {
                    alg.div().all(|r| !(alg.ok(p, r, p2) && alg.ok(r, q2, q)) || alg.ok(s, r, s2))
                };
                fn search(
                    alg: &Algebra,
                    (a, b): (usize, usize),
                    sides: &[(usize, usize)],
                    chosen: &mut Vec<usize>,
                    compatible: &dyn Fn((usize, usize), usize, (usize, usize), usize) -> bool,
                ) -> bool {
                    let i = chosen.len();
                    if i == sides.len() {
                        return true;
                    }
                    let pq = sides[i];
                    for s in alg.div() {
                        if alg.ok(a, s, pq.0)
                            && alg.ok(b, alg.conv[pq.1], s)
                            && compatible(pq, s, pq, s)
                            && (0..i).all(|j| {
                                compatible(pq, s, sides[j], chosen[j]) && compatible(sides[j], chosen[j], pq, s)
                            })
                        {
                            chosen.push(s);
                            if search(alg, (a, b), sides, chosen, compatible) {
                                return true;
                            }
                            chosen.pop();
                        }
                    }
                    false
                }
                let mut chosen = Vec::new();
                if !search(alg, (a, b), &sides, &mut chosen, &compatible) {
                    return None;
                }
                for (&(p, q), &s) in sides.iter().zip(&chosen) {
                    rows[(c * k + a) * k + b][p * k + q] = s;
                }
            }
        }
    }
    Some(rows.iter().map(|r| digits(r)).collect())
}

fn find_strategy(alg: &Algebra) -> Option<Cert> {
    strategy_rows(alg).map(|rows| Cert::Strategy { rows })
}

// -------------------------------------------------------------------------------------------
// Refinements

/// A structure whose pairs of distinct points have one of the labels `0..conv.len()`, with the
/// converse of each label and the triples of labels `(x -> z, z -> y, x -> y)` of its triangles.
struct Structure {
    description: String,
    conv: Vec<usize>,
    triangles: BTreeSet<(usize, usize, usize)>,
}

/// Pairs of distinct points of a dense linear order whose points are divided into `m` dense
/// classes, numbered modulo `m`: the label of a pair is the difference of the classes together
/// with the order of the two points.
fn classed_order(m: usize) -> Structure {
    let label = |d: usize, less: bool| 2 * d + usize::from(!less);
    let mut conv = vec![0; 2 * m];
    for d in 0..m {
        for less in [true, false] {
            conv[label(d, less)] = label((m - d) % m, !less);
        }
    }
    let mut triangles = BTreeSet::new();
    for cls in 0..m * m * m {
        let cls = [cls / m / m, cls / m % m, cls % m];
        for pos in permutations(3) {
            let lab = |x: usize, y: usize| label((cls[y] + m - cls[x]) % m, pos[x] < pos[y]);
            triangles.insert((lab(0, 2), lab(2, 1), lab(0, 1)));
        }
    }
    let description = format!(
        "pairs of distinct points of a dense linear order whose points are divided into {m} dense \
         classes, numbered modulo {m}, where the atom of a pair records the difference of the two \
         classes and the order of the two points"
    );
    Structure { description, conv, triangles }
}

/// Pairs of distinct points of a dense subset of a circle of circumference `m` in which no
/// distance is an integer: the label of a pair is the integer part of the clockwise distance.
fn circle_sectors(m: usize) -> Structure {
    let conv = (0..m).map(|x| m - 1 - x).collect();
    let mut triangles = BTreeSet::new();
    for p in 0..m {
        for q in 0..m {
            triangles.insert((p, q, (p + q) % m));
            triangles.insert((p, q, (p + q + 1) % m));
        }
    }
    let description = format!(
        "pairs of distinct points of a dense subset of a circle of circumference {m} in which no \
         distance is an integer, where the atom of a pair records the integer part of the \
         clockwise distance"
    );
    Structure { description, conv, triangles }
}

/// The atom structure of a structure, in the format of the catalog.
fn atom_structure(st: &Structure) -> (Algebra, Vec<String>, Vec<String>, Vec<String>) {
    let labels = st.conv.len();
    let mut letters = "abcdefghijklmnopqrstuvwxyz".chars();
    let (mut symm, mut nsymm) = (Vec::new(), Vec::new());
    let mut name = vec![String::new(); labels];
    for x in 0..labels {
        if st.conv[x] == x {
            name[x] = letters.next().unwrap().to_string();
            symm.push(name[x].clone());
        }
    }
    for x in 0..labels {
        if name[x].is_empty() {
            name[x] = letters.next().unwrap().to_string();
            name[st.conv[x]] = format!("{}~", name[x]);
            nsymm.push(name[x].clone());
        }
    }
    let (mut cycles, mut seen) = (Vec::new(), HashSet::new());
    for &c in &st.triangles {
        if seen.contains(&c) {
            continue;
        }
        let mut todo = vec![c];
        while let Some((r, u, t)) = todo.pop() {
            if seen.insert((r, u, t)) {
                assert!(st.triangles.contains(&(r, u, t)));
                todo.push((st.conv[r], t, u));
                todo.push((t, st.conv[u], r));
            }
        }
        cycles.push(format!("{}{}{}", name[c.0], name[c.1], name[c.2]));
    }
    (Algebra::new(&symm, &nsymm, &cycles), symm, nsymm, cycles)
}

fn is_quotient(b: &Algebra, a: &Algebra, pi: &[usize]) -> bool {
    let rng = 0..b.k;
    pi[0] == 0
        && pi[1..].iter().all(|&x| x != 0)
        && rng.clone().all(|x| pi[b.conv[x]] == a.conv[pi[x]])
        && rng.clone().all(|p| {
            rng.clone().all(|q| rng.clone().all(|r| !b.ok(p, q, r) || a.ok(pi[p], pi[q], pi[r])))
        })
        && (0..a.k).all(|x| {
            (0..a.k).all(|y| {
                rng.clone().all(|r| {
                    !a.ok(x, y, pi[r])
                        || rng.clone().any(|p| rng.clone().any(|q| pi[p] == x && pi[q] == y && b.ok(p, q, r)))
                })
            })
        })
}

/// All sequences of `len` elements of `items`, in lexicographic order.
fn sequences(items: &[usize], len: usize) -> Vec<Vec<usize>> {
    let mut out = vec![vec![]];
    for _ in 0..len {
        out = out
            .iter()
            .flat_map(|seq| items.iter().map(move |&x| seq.iter().copied().chain([x]).collect()))
            .collect();
    }
    out
}

fn find_refinement(alg: &Algebra) -> Option<Cert> {
    let candidates = [2, 3, 4].into_iter().map(classed_order).chain((3..13).map(circle_sectors));
    let symmetric: Vec<usize> = alg.div().filter(|&x| alg.conv[x] == x).collect();
    let all: Vec<usize> = alg.div().collect();
    for st in candidates {
        let (b, symm, nsymm, cycles) = atom_structure(&st);
        let mut rows: Option<Option<Vec<String>>> = None;
        for sv in sequences(&symmetric, symm.len()) {
            for pv in sequences(&all, nsymm.len()) {
                let mut pi = vec![0];
                pi.extend(&sv);
                for &x in &pv {
                    pi.extend([x, alg.conv[x]]);
                }
                if is_quotient(&b, alg, &pi) {
                    if let Some(rows) = rows.get_or_insert_with(|| strategy_rows(&b)) {
                        return Some(Cert::Refinement {
                            description: st.description,
                            symm,
                            nsymm,
                            cycles,
                            map: pi,
                            rows: rows.clone(),
                        });
                    }
                }
            }
        }
    }
    None
}

// -------------------------------------------------------------------------------------------
// Valuation colourings

/// Whether `col[r][d]`, for a residue `r` modulo `m` and a digit `0 < d < p`, is a valuation
/// colouring: the conditions of `CycleCode.IsValuation` in `Solution/Theory/Valuation.lean`.
fn is_valuation(alg: &Algebra, m: usize, p: usize, col: &[Vec<usize>]) -> bool {
    let all = |f: &dyn Fn(usize, usize) -> bool| (0..m).all(|r| (1..p).all(|d| f(r, d)));
    let any = |f: &dyn Fn(usize, usize) -> bool| (0..m).any(|r| (1..p).any(|d| f(r, d)));
    all(&|r, d| {
        let c = col[r][d];
        col[r][p - d] == alg.conv[c]
            && all(&|r2, d2| {
                let c2 = col[r2][d2];
                alg.ok(c, c2, c) && alg.ok(c, c2, c2) && alg.ok(c, col[r][p - d], c2)
            })
            && (1..p).all(|d2| (d + d2) % p == 0 || alg.ok(c, col[r][d2], col[r][(d + d2) % p]))
            && alg.div().all(|a| {
                alg.div().all(|b| {
                    !alg.ok(a, b, c)
                        || a == c
                        || b == c
                        || any(&|r2, d2| a == col[r2][d2] && b == col[r2][p - d2])
                        || (1..p).any(|d1| {
                            (1..p).any(|d2| (d1 + d2) % p == d && a == col[r][d1] && b == col[r][d2])
                        })
                })
            })
    }) && alg.div().all(|a| any(&|r, d| col[r][d] == a))
}

fn find_valuation(alg: &Algebra) -> Option<Cert> {
    let atoms: Vec<usize> = alg.div().collect();
    // a valuation colouring uses every atom, and any two of its colours satisfy these conditions
    let possible = alg.div().all(|c| {
        alg.div().all(|c2| alg.ok(c, c2, c) && alg.ok(c, c2, c2) && alg.ok(c, alg.conv[c], c2))
    });
    if !possible {
        return None;
    }
    // the bases up to 5 and the periods up to 4 for which there are at most `4^10` colourings
    for p in 2..=5 {
        for m in 1..=4 {
            if m * (p - 1) > 10 {
                continue;
            }
            for values in sequences(&atoms, m * (p - 1)) {
                let col: Vec<Vec<usize>> = values
                    .chunks(p - 1)
                    .map(|row| std::iter::once(0).chain(row.iter().copied()).collect())
                    .collect();
                if is_valuation(alg, m, p, &col) {
                    let rows = col.iter().map(|row| digits(row)).collect();
                    return Some(Cert::Valuation { period: m, base: p, rows });
                }
            }
        }
    }
    // larger bases: the colour of a digit determines that of its opposite, so that only half of
    // the digits are free
    for p in 6..=21 {
        for m in 1..=4 {
            let half = p / 2;
            if m * half > 10 {
                continue;
            }
            for values in sequences(&atoms, m * half) {
                let mut col = vec![vec![0; p]; m];
                let mut fine = true;
                for (r, row) in values.chunks(half).enumerate() {
                    for (i, &c) in row.iter().enumerate() {
                        let d = i + 1;
                        fine &= d != p - d || alg.conv[c] == c;
                        col[r][d] = c;
                        col[r][p - d] = alg.conv[c];
                    }
                }
                if fine && is_valuation(alg, m, p, &col) {
                    let rows = col.iter().map(|row| digits(row)).collect();
                    return Some(Cert::Valuation { period: m, base: p, rows });
                }
            }
        }
    }
    None
}

// -------------------------------------------------------------------------------------------
// Trees of tables

/// A table for a representation on the sequences of digits with finite support, where the atom
/// of two sequences is the entry of the table at their digits at the first index where they
/// differ: the conditions of `CycleCode.IsTreeTable` in `Solution/Theory/TreeTable.lean`.
fn is_tree_table(alg: &Algebra, t: &Table) -> bool {
    let (n, k) = (t.len(), alg.k);
    let pairs: Vec<(usize, usize)> = (0..n).flat_map(|d| (0..n).map(move |e| (d, e))).filter(|(d, e)| d != e).collect();
    pairs.iter().all(|&(d, e)| {
        let c = t[d][e];
        c != 0
            && c < k
            && t[e][d] == alg.conv[c]
            && (0..n).all(|g| g == d || g == e || alg.ok(t[d][g], t[g][e], c))
            && pairs.iter().all(|&(d2, e2)| {
                let c2 = t[d2][e2];
                alg.ok(c, c2, c) && alg.ok(c, c2, c2) && alg.ok(c, alg.conv[c], c2)
            })
            && (1..k).all(|a| {
                (1..k).all(|b| {
                    !alg.ok(a, b, c)
                        || a == c
                        || b == c
                        || b == alg.conv[a]
                        || (0..n).any(|g| g != d && g != e && t[d][g] == a && t[g][e] == b)
                })
            })
    }) && (1..k).all(|a| (1..n).any(|e| t[0][e] == a))
}

/// A table of a tree of tables with `n` digits, found with a SAT solver.
fn tree_table(alg: &Algebra, n: usize) -> Option<Table> {
    use varisat::{ExtendFormula, Lit, Solver};
    let k = alg.k;
    let mut count = 0isize;
    let mut fresh = || {
        count += 1;
        Lit::from_dimacs(count)
    };
    // `x[d][e][a]` for `d < e`: the entry `(d, e)` is the atom `a`
    let x: Vec<Vec<Vec<Lit>>> = (0..n).map(|_| (0..n).map(|_| (0..k).map(|_| fresh()).collect()).collect()).collect();
    let entry = |d: usize, e: usize, a: usize| if d < e { x[d][e][a] } else { x[e][d][alg.conv[a]] };
    let mut solver = Solver::new();
    for d in 0..n {
        for e in d + 1..n {
            solver.add_clause(&alg.div().map(|a| entry(d, e, a)).collect::<Vec<_>>());
            solver.add_clause(&[!entry(d, e, 0)]);
            for a in alg.div() {
                for b in a + 1..k {
                    solver.add_clause(&[!entry(d, e, a), !entry(d, e, b)]);
                }
            }
        }
    }
    for d in 0..n {
        for e in 0..n {
            if d == e {
                continue;
            }
            for g in (0..n).filter(|&g| g != d && g != e) {
                for a in alg.div() {
                    for b in alg.div() {
                        for c in alg.div() {
                            if !alg.ok(a, b, c) {
                                solver.add_clause(&[!entry(d, g, a), !entry(g, e, b), !entry(d, e, c)]);
                            }
                        }
                    }
                }
            }
            // the cycles that need a third digit as a witness
            for c in alg.div() {
                for a in alg.div() {
                    for b in alg.div() {
                        if !alg.ok(a, b, c) || a == c || b == c || b == alg.conv[a] {
                            continue;
                        }
                        let mut clause = vec![!entry(d, e, c)];
                        for g in (0..n).filter(|&g| g != d && g != e) {
                            let y = fresh();
                            solver.add_clause(&[!y, entry(d, g, a)]);
                            solver.add_clause(&[!y, entry(g, e, b)]);
                            clause.push(y);
                        }
                        solver.add_clause(&clause);
                    }
                }
            }
        }
    }
    for a in alg.div() {
        solver.add_clause(&(1..n).map(|e| entry(0, e, a)).collect::<Vec<_>>());
    }
    if !solver.solve().expect("the SAT solver failed") {
        return None;
    }
    let model: HashSet<Lit> = solver.model().unwrap().into_iter().collect();
    let table: Table = (0..n)
        .map(|d| (0..n).map(|e| if d == e { 0 } else { alg.div().find(|&a| model.contains(&entry(d, e, a))).unwrap() }).collect())
        .collect();
    Some(table)
}

/// A tree of tables with at most 10 digits.
fn find_tree(alg: &Algebra) -> Option<Cert> {
    let possible = alg.div().all(|c| {
        alg.div().all(|c2| alg.ok(c, c2, c) && alg.ok(c, c2, c2) && alg.ok(c, alg.conv[c], c2))
    });
    if !possible {
        return None;
    }
    // `CERTGEN_TREE` raises the number of digits for an experiment
    let most = std::env::var("CERTGEN_TREE").ok().and_then(|x| x.parse().ok()).unwrap_or(10);
    let table = (alg.k..=most).find_map(|n| tree_table(alg, n))?;
    assert!(is_tree_table(alg, &table));
    Some(Cert::Tree { rows: table.iter().map(|r| digits(r)).collect() })
}

// -------------------------------------------------------------------------------------------
// Trees of tables on their nodes

/// Whether an atom labels a pair from the digit `0` to another extended digit.
fn node_out0(t: &Table, a: usize) -> bool {
    (1..t.len()).any(|v| t[0][v] == a)
}

/// Whether an atom labels a pair from a node to a node that leaves its branch at a digit `0` or
/// at its end.
fn node_out(t: &Table, a: usize) -> bool {
    let n = t.len() - 1;
    node_out0(t, a) || (0..n).any(|v| t[n][v] == a)
}

/// A table for a representation on the nodes of a tree, where the atom of two nodes is the entry
/// of the table at their digits at the first index where they differ, and the last row and
/// column stand for the end of a node: the conditions of `CycleCode.IsNodeTable` in
/// `Solution/Theory/NodeTable.lean`.
fn is_node_table(alg: &Algebra, t: &Table) -> bool {
    let (m, k) = (t.len(), alg.k);
    let n = m - 1;
    let pairs: Vec<(usize, usize)> = (0..m).flat_map(|u| (0..m).map(move |w| (u, w))).filter(|(u, w)| u != w).collect();
    n > 0
        && pairs.iter().all(|&(u, w)| {
            let c = t[u][w];
            c != 0
                && c < k
                && t[w][u] == alg.conv[c]
                && (0..m).all(|v| v == u || v == w || alg.ok(t[u][v], t[v][w], c))
                && pairs.iter().all(|&(p, q)| {
                    let c2 = t[p][q];
                    (w == n || alg.ok(c, c2, c)) && (u == n || (alg.ok(c2, c, c) && alg.ok(c, alg.conv[c], c2)))
                })
                && (1..k).all(|a| {
                    (1..k).all(|b| {
                        !alg.ok(a, b, c)
                            || (0..m).any(|v| v != u && v != w && t[u][v] == a && t[v][w] == b)
                            || (u < n && b == c && node_out(t, a))
                            || (w < n && a == c && node_out(t, alg.conv[b]))
                            || (b == alg.conv[a] && node_out0(t, a))
                    })
                })
        })
        && (1..k).all(|a| node_out(t, a))
}

/// A table of a tree of tables on its nodes with `n` digits, found with a SAT solver.
fn node_table(alg: &Algebra, n: usize) -> Option<Table> {
    use varisat::{ExtendFormula, Lit, Solver};
    let (k, m) = (alg.k, n + 1);
    let mut count = 0isize;
    let mut fresh = || {
        count += 1;
        Lit::from_dimacs(count)
    };
    // `x[u][w][a]` for `u < w`: the entry `(u, w)` is the atom `a`
    let x: Vec<Vec<Vec<Lit>>> = (0..m).map(|_| (0..m).map(|_| (0..k).map(|_| fresh()).collect()).collect()).collect();
    let entry = |u: usize, w: usize, a: usize| if u < w { x[u][w][a] } else { x[w][u][alg.conv[a]] };
    let pairs: Vec<(usize, usize)> = (0..m).flat_map(|u| (0..m).map(move |w| (u, w))).filter(|(u, w)| u != w).collect();
    let mut solver = Solver::new();
    for u in 0..m {
        for w in u + 1..m {
            solver.add_clause(&alg.div().map(|a| entry(u, w, a)).collect::<Vec<_>>());
            solver.add_clause(&[!entry(u, w, 0)]);
            for a in alg.div() {
                for b in a + 1..k {
                    solver.add_clause(&[!entry(u, w, a), !entry(u, w, b)]);
                }
            }
        }
    }
    // every atom starts a pair at the digit `0`, or at the end of a node; `out0[a]` is the former
    let out0: Vec<Lit> = (0..k).map(|_| fresh()).collect();
    for a in alg.div() {
        let mut clause = vec![!out0[a]];
        clause.extend((1..m).map(|v| entry(0, v, a)));
        solver.add_clause(&clause);
        let mut clause = vec![out0[a]];
        clause.extend((0..n).map(|v| entry(n, v, a)));
        solver.add_clause(&clause);
    }
    for &(u, w) in &pairs {
        for &(p, q) in &pairs {
            for c in alg.div() {
                for c2 in alg.div() {
                    let fine = (w == n || alg.ok(c, c2, c)) && (u == n || (alg.ok(c2, c, c) && alg.ok(c, alg.conv[c], c2)));
                    if !fine {
                        solver.add_clause(&[!entry(u, w, c), !entry(p, q, c2)]);
                    }
                }
            }
        }
        for v in (0..m).filter(|&v| v != u && v != w) {
            for a in alg.div() {
                for b in alg.div() {
                    for c in alg.div() {
                        if !alg.ok(a, b, c) {
                            solver.add_clause(&[!entry(u, v, a), !entry(v, w, b), !entry(u, w, c)]);
                        }
                    }
                }
            }
        }
        for c in alg.div() {
            for a in alg.div() {
                for b in alg.div() {
                    // a witness on the branch of one of the two nodes exists for every atom
                    if !alg.ok(a, b, c) || (u < n && b == c) || (w < n && a == c) {
                        continue;
                    }
                    let mut clause = vec![!entry(u, w, c)];
                    for v in (0..m).filter(|&v| v != u && v != w) {
                        let y = fresh();
                        solver.add_clause(&[!y, entry(u, v, a)]);
                        solver.add_clause(&[!y, entry(v, w, b)]);
                        clause.push(y);
                    }
                    if b == alg.conv[a] {
                        clause.push(out0[a]);
                    }
                    solver.add_clause(&clause);
                }
            }
        }
    }
    if !solver.solve().expect("the SAT solver failed") {
        return None;
    }
    let model: HashSet<Lit> = solver.model().unwrap().into_iter().collect();
    let table: Table = (0..m)
        .map(|u| (0..m).map(|w| if u == w { 0 } else { alg.div().find(|&a| model.contains(&entry(u, w, a))).unwrap() }).collect())
        .collect();
    Some(table)
}

/// A tree of tables on its nodes with at most 8 digits.
fn find_node(alg: &Algebra) -> Option<Cert> {
    let table = (1..=8).find_map(|n| node_table(alg, n))?;
    assert!(is_node_table(alg, &table));
    Some(Cert::Node { rows: table.iter().map(|r| digits(r)).collect() })
}

// -------------------------------------------------------------------------------------------
// Trees of tables with levels

/// Whether two extended digits and a comparison of levels can belong to a pair of nodes, where
/// `n` is the end of a node and `s` tells whether the first node has the smaller level.
fn level_val(n: usize, u: usize, w: usize, s: bool) -> bool {
    u != w && (u != n || s) && (w != n || !s)
}

/// Whether three comparisons of levels, of the pairs `(x, z)`, `(z, y)` and `(x, y)`, can belong
/// to three nodes.
fn level_comp(s1: bool, s2: bool, s3: bool) -> bool {
    (!s1 || !s2 || s3) && (s1 || s2 || !s3)
}

const BOOLS: [bool; 2] = [false, true];

/// The entry of a table with levels: row `u`, column `w`, comparison `s`.
fn level_entry(t: &Table, u: usize, w: usize, s: bool) -> usize {
    t[u][2 * w + s as usize]
}

/// Whether an atom labels a pair from a node to a node that leaves its branch, with the
/// comparison `s` of their levels: `CycleCode.LevelExit`.
fn level_exit(t: &Table, a: usize, s: bool) -> bool {
    let n = t.len() - 1;
    (1..n).any(|v| level_entry(t, 0, v, s) == a)
        || (!s && level_entry(t, 0, n, false) == a)
        || (s && (0..n).any(|v| level_entry(t, n, v, true) == a))
}

/// A table for a representation on the nodes of a tree with levels, where the atom of two nodes
/// is the entry of the table at their digits at the first index where they differ and at the
/// comparison of their levels: the conditions of `CycleCode.IsLevelTable` in
/// `Solution/Theory/LevelTable.lean`.
fn is_level_table(alg: &Algebra, t: &Table) -> bool {
    let (m, k) = (t.len(), alg.k);
    let n = m - 1;
    let e = |u: usize, w: usize, s: bool| level_entry(t, u, w, s);
    let val = |u: usize, w: usize, s: bool| level_val(n, u, w, s);
    let triples: Vec<(bool, bool, bool)> = BOOLS
        .iter()
        .flat_map(|&a| BOOLS.iter().flat_map(move |&b| BOOLS.iter().map(move |&c| (a, b, c))))
        .filter(|&(a, b, c)| level_comp(a, b, c))
        .collect();
    let pairs: Vec<(usize, usize)> = (0..m).flat_map(|p| (0..m).map(move |q| (p, q))).collect();
    let labels = (0..m).all(|u| {
        (0..m).all(|w| {
            BOOLS.iter().all(|&s| {
                !val(u, w, s) || (e(u, w, s) != 0 && e(u, w, s) < k && e(w, u, !s) == alg.conv[e(u, w, s)])
            })
        })
    });
    let consistent = triples.iter().all(|&(s1, s2, s3)| {
        (0..m).all(|u| {
            (0..m).all(|v| {
                (0..m).all(|w| !(val(u, v, s1) && val(v, w, s2) && val(u, w, s3)) || alg.ok(e(u, v, s1), e(v, w, s2), e(u, w, s3)))
                    && pairs.iter().all(|&(p, q)| {
                        (!(v < n && val(u, v, s1) && val(p, q, s2) && val(u, v, s3))
                            || alg.ok(e(u, v, s1), e(p, q, s2), e(u, v, s3)))
                            && (!(u < n && val(p, q, s1) && val(u, v, s2) && val(u, v, s3))
                                || alg.ok(e(p, q, s1), e(u, v, s2), e(u, v, s3)))
                            && (!(u < n && val(u, v, s1) && val(v, u, s2) && val(p, q, s3))
                                || alg.ok(e(u, v, s1), e(v, u, s2), e(p, q, s3)))
                    })
            })
        })
    });
    let witnessed = (0..m).all(|u| {
        (0..m).all(|w| {
            BOOLS.iter().all(|&s| {
                !val(u, w, s)
                    || (1..k).all(|a| {
                        (1..k).all(|b| {
                            let both = |f: &dyn Fn(bool, bool) -> bool| {
                                BOOLS.iter().any(|&s1| BOOLS.iter().any(|&s2| level_comp(s1, s2, s) && f(s1, s2)))
                            };
                            !alg.ok(a, b, e(u, w, s))
                                || (0..n).any(|v| {
                                    both(&|s1, s2| val(u, v, s1) && val(v, w, s2) && e(u, v, s1) == a && e(v, w, s2) == b)
                                })
                                || (u < n && both(&|s1, s2| val(u, w, s2) && level_exit(t, a, s1) && e(u, w, s2) == b))
                                || (w < n
                                    && both(&|s1, s2| val(u, w, s1) && e(u, w, s1) == a && level_exit(t, alg.conv[b], !s2)))
                                || (1..n).any(|v| both(&|s1, s2| e(0, v, s1) == a && e(v, 0, s2) == b))
                                || (e(0, n, false) == a && e(n, 0, true) == b)
                        })
                    })
            })
        })
    });
    n > 0 && labels && consistent && witnessed && (1..k).all(|a| level_exit(t, a, false) || level_exit(t, a, true))
}

/// A table of a tree of tables with levels with `n` digits, found with a SAT solver.
fn level_table(alg: &Algebra, n: usize) -> Option<Table> {
    use varisat::{ExtendFormula, Lit, Solver};
    let (k, m) = (alg.k, n + 1);
    let mut count = 0isize;
    let mut fresh = || {
        count += 1;
        Lit::from_dimacs(count)
    };
    // `x[u][w][s][a]` for `u < w`: the entry `(u, w, s)` is the atom `a`
    let x: Vec<Vec<Vec<Vec<Lit>>>> =
        (0..m).map(|_| (0..m).map(|_| (0..2).map(|_| (0..k).map(|_| fresh()).collect()).collect()).collect()).collect();
    let entry = |u: usize, w: usize, s: bool, a: usize| {
        if u < w {
            x[u][w][s as usize][a]
        } else {
            x[w][u][!s as usize][alg.conv[a]]
        }
    };
    let val = |u: usize, w: usize, s: bool| level_val(n, u, w, s);
    let mut solver = Solver::new();
    for u in 0..m {
        for w in u + 1..m {
            for s in BOOLS {
                if !val(u, w, s) {
                    continue;
                }
                solver.add_clause(&alg.div().map(|a| entry(u, w, s, a)).collect::<Vec<_>>());
                solver.add_clause(&[!entry(u, w, s, 0)]);
                for a in alg.div() {
                    for b in a + 1..k {
                        solver.add_clause(&[!entry(u, w, s, a), !entry(u, w, s, b)]);
                    }
                }
            }
        }
    }
    let bad: Vec<(usize, usize, usize)> = alg
        .div()
        .flat_map(|a| alg.div().flat_map(move |b| alg.div().map(move |c| (a, b, c))))
        .filter(|&(a, b, c)| !alg.ok(a, b, c))
        .collect();
    let pairs: Vec<(usize, usize)> = (0..m).flat_map(|p| (0..m).map(move |q| (p, q))).collect();
    type Place = (usize, usize, bool);
    let forbid = |solver: &mut Solver, p1: Place, p2: Place, p3: Place| {
        if val(p1.0, p1.1, p1.2) && val(p2.0, p2.1, p2.2) && val(p3.0, p3.1, p3.2) {
            for &(a, b, c) in &bad {
                solver.add_clause(&[!entry(p1.0, p1.1, p1.2, a), !entry(p2.0, p2.1, p2.2, b), !entry(p3.0, p3.1, p3.2, c)]);
            }
        }
    };
    for s1 in BOOLS {
        for s2 in BOOLS {
            for s3 in BOOLS {
                if !level_comp(s1, s2, s3) {
                    continue;
                }
                for u in 0..m {
                    for v in 0..m {
                        for w in 0..m {
                            forbid(&mut solver, (u, v, s1), (v, w, s2), (u, w, s3));
                        }
                        for &(p, q) in &pairs {
                            if v < n {
                                forbid(&mut solver, (u, v, s1), (p, q, s2), (u, v, s3));
                            }
                            if u < n {
                                forbid(&mut solver, (p, q, s1), (u, v, s2), (u, v, s3));
                                forbid(&mut solver, (u, v, s1), (v, u, s2), (p, q, s3));
                            }
                        }
                    }
                }
            }
        }
    }
    // `exit[a][s]` implies that the atom `a` labels a pair to a node that leaves the branch
    let exit: Vec<Vec<Lit>> = (0..k).map(|_| (0..2).map(|_| fresh()).collect()).collect();
    for a in alg.div() {
        let mut clause = vec![!exit[a][0]];
        clause.extend((1..n).map(|v| entry(0, v, false, a)));
        clause.push(entry(0, n, false, a));
        solver.add_clause(&clause);
        let mut clause = vec![!exit[a][1]];
        clause.extend((1..n).map(|v| entry(0, v, true, a)));
        clause.extend((0..n).map(|v| entry(n, v, true, a)));
        solver.add_clause(&clause);
        solver.add_clause(&[exit[a][0], exit[a][1]]);
    }
    for u in 0..m {
        for w in 0..m {
            for s in BOOLS {
                if !val(u, w, s) {
                    continue;
                }
                for c in alg.div() {
                    for a in alg.div() {
                        for b in alg.div() {
                            if !alg.ok(a, b, c) {
                                continue;
                            }
                            let mut clause = vec![!entry(u, w, s, c)];
                            let mut both = |solver: &mut Solver, l1: Lit, l2: Lit| {
                                let y = fresh();
                                solver.add_clause(&[!y, l1]);
                                solver.add_clause(&[!y, l2]);
                                clause.push(y);
                            };
                            for s1 in BOOLS {
                                for s2 in BOOLS {
                                    if !level_comp(s1, s2, s) {
                                        continue;
                                    }
                                    for v in 0..n {
                                        if val(u, v, s1) && val(v, w, s2) {
                                            both(&mut solver, entry(u, v, s1, a), entry(v, w, s2, b));
                                        }
                                        if v > 0 {
                                            both(&mut solver, entry(0, v, s1, a), entry(v, 0, s2, b));
                                        }
                                    }
                                    if u < n && val(u, w, s2) {
                                        both(&mut solver, exit[a][s1 as usize], entry(u, w, s2, b));
                                    }
                                    if w < n && val(u, w, s1) {
                                        both(&mut solver, entry(u, w, s1, a), exit[alg.conv[b]][!s2 as usize]);
                                    }
                                }
                            }
                            both(&mut solver, entry(0, n, false, a), entry(n, 0, true, b));
                            solver.add_clause(&clause);
                        }
                    }
                }
            }
        }
    }
    if !solver.solve().expect("the SAT solver failed") {
        return None;
    }
    let model: HashSet<Lit> = solver.model().unwrap().into_iter().collect();
    let table: Table = (0..m)
        .map(|u| {
            (0..2 * m)
                .map(|j| {
                    let (w, s) = (j / 2, j % 2 == 1);
                    if val(u, w, s) {
                        alg.div().find(|&a| model.contains(&entry(u, w, s, a))).unwrap()
                    } else {
                        0
                    }
                })
                .collect()
        })
        .collect();
    Some(table)
}

/// A tree of tables with levels with at most 5 digits.
fn find_level(alg: &Algebra) -> Option<Cert> {
    let table = (1..=5).find_map(|n| level_table(alg, n))?;
    assert!(is_level_table(alg, &table));
    Some(Cert::Level { rows: table.iter().map(|r| digits(r)).collect() })
}

// -------------------------------------------------------------------------------------------
// Trees of circles

/// The atoms of the sectors of a circle that is a tree of tables with infinitely many digits:
/// the conditions of `CycleCode.IsCircleTable` in `Solution/Theory/CircleTable.lean`.
fn is_circle_table(alg: &Algebra, atoms: &[usize]) -> bool {
    let (m, k) = (atoms.len(), alg.k);
    m > 0
        && (0..m).all(|p| atoms[p] != 0 && atoms[p] < k && atoms[m - 1 - p] == alg.conv[atoms[p]])
        && (0..m).all(|p| {
            (0..m).all(|q| {
                let (a, b) = (atoms[p], atoms[q]);
                alg.ok(a, b, atoms[(p + q) % m])
                    && alg.ok(a, b, atoms[(p + q + 1) % m])
                    && alg.ok(a, b, a)
                    && alg.ok(a, b, b)
                    && alg.ok(a, alg.conv[a], b)
            })
        })
        && alg.div().all(|a| atoms.contains(&a))
        && (0..m).all(|c| {
            alg.div().all(|a| {
                alg.div().all(|b| {
                    !alg.ok(a, b, atoms[c])
                        || a == atoms[c]
                        || b == atoms[c]
                        || b == alg.conv[a]
                        || (0..m).any(|p| {
                            (0..m).any(|q| {
                                atoms[p] == a && atoms[q] == b && (c == (p + q) % m || c == (p + q + 1) % m)
                            })
                        })
                })
            })
        })
}

/// A tree of circles with at most 12 sectors.
fn find_circle(alg: &Algebra) -> Option<Cert> {
    let all: Vec<usize> = alg.div().collect();
    for m in 2..=12 {
        // the atoms of the first half of the sectors give the others
        for first in sequences(&all, (m + 1) / 2) {
            let mut atoms = vec![0; m];
            for (p, &a) in first.iter().enumerate() {
                atoms[p] = a;
                atoms[m - 1 - p] = alg.conv[a];
            }
            if is_circle_table(alg, &atoms) {
                return Some(Cert::Circle { atoms });
            }
        }
    }
    None
}

// -------------------------------------------------------------------------------------------
// Models of single algebras

/// The models that a Lean file gives for one algebra each: the name of the model, the converses
/// of the atoms of the algebra and its cycles, as the bits `(a * k + b) * k + c` of a number.
const MODELS: [(&str, &[usize], u128); 1] =
    [("weighted-tree", &[0, 2, 1, 4, 3], 22332982735165336346680368478290186305)];

/// A model of `MODELS` for this algebra.
fn find_model(alg: &Algebra) -> Option<Cert> {
    let k = alg.k;
    if k * k * k > 128 {
        return None;
    }
    let mask = alg.triples().iter().fold(0u128, |m, &(a, b, c)| m | 1 << ((a * k + b) * k + c));
    let (name, _, _) = MODELS.iter().find(|(_, conv, cycles)| alg.conv == *conv && mask == *cycles)?;
    Some(Cert::Model { name: name.to_string() })
}

// -------------------------------------------------------------------------------------------
// Refutations

/// A network: its number of points and its labels, row by row.
type Network = (usize, Vec<u8>);

type Proof = Option<Rc<Vec<Vec<usize>>>>;

/// A search for refutations that use networks with at most `pebbles` points.
struct Refuter<'a> {
    alg: &'a Algebra,
    pebbles: usize,
    memo: HashMap<(Network, usize), Proof>,
    /// Set when the search has examined `REFUTER_LIMIT` networks, and is given up.
    exhausted: bool,
}

/// The number of networks, counted with their rank, that a search for a refutation by steps
/// examines before it gives up.
const REFUTER_LIMIT: usize = 200_000;

impl Refuter<'_> {
    /// The consistent labellings of the edges from the points of the network to a new point `z`
    /// with `i -> z` labelled `a` and `z -> j` labelled `b`, in lexicographic order.
    fn extensions(&self, (n, net): &Network, (i, j, a, b): (usize, usize, usize, usize)) -> Vec<Vec<usize>> {
        fn search(
            r: &Refuter,
            (n, net): (usize, &[u8]),
            (i, j, a, b): (usize, usize, usize, usize),
            lab: &mut Vec<usize>,
            out: &mut Vec<Vec<usize>>,
        ) {
            let t = lab.len();
            if t == n {
                out.push(lab.clone());
                return;
            }
            let candidates = if t == i { a..a + 1 } else { r.alg.div() };
            for x in candidates {
                if (t != j || r.alg.conv[x] == b)
                    && (0..t).all(|s| r.alg.ok(net[s * n + t] as usize, x, lab[s]))
                {
                    lab.push(x);
                    search(r, (n, net), (i, j, a, b), lab, out);
                    lab.pop();
                }
            }
        }
        let mut out = Vec::new();
        if i != j || self.alg.conv[a] == b {
            search(self, (*n, net), (i, j, a, b), &mut Vec::new(), &mut out);
        }
        out
    }

    fn defects(&self, (n, net): &Network) -> Vec<(usize, usize, usize, usize)> {
        let n = *n;
        let at = |x: usize, y: usize| net[x * n + y] as usize;
        let mut out = Vec::new();
        for i in 0..n {
            for j in 0..n {
                for a in self.alg.div() {
                    for b in self.alg.div() {
                        if self.alg.ok(a, b, at(i, j)) && !(0..n).any(|z| at(i, z) == a && at(z, j) == b) {
                            out.push((i, j, a, b));
                        }
                    }
                }
            }
        }
        out
    }

    /// A refutation of the network with at most `rank` nested witness steps.
    fn dead(&mut self, network: &Network, rank: usize) -> Proof {
        let key = (network.clone(), rank);
        if let Some(proof) = self.memo.get(&key) {
            return proof.clone();
        }
        if self.exhausted || self.memo.len() >= REFUTER_LIMIT {
            self.exhausted = true;
            return None;
        }
        let (n, net) = network;
        let n = *n;
        let mut proof: Option<Vec<Vec<usize>>> = None;
        if n < self.pebbles {
            let mut options = Vec::new();
            for d in self.defects(network) {
                let exts = self.extensions(network, d);
                if exts.is_empty() {
                    proof = Some(vec![vec![d.0, d.1, d.2, d.3]]);
                    break;
                }
                options.push((d, exts));
            }
            if proof.is_none() && rank > 0 {
                options.sort_by_key(|(_, exts)| exts.len());
                'options: for ((i, j, a, b), exts) in options {
                    let mut steps = vec![vec![i, j, a, b]];
                    for lab in exts {
                        let mut ext = Vec::with_capacity((n + 1) * (n + 1));
                        for s in 0..n {
                            ext.extend_from_slice(&net[s * n..(s + 1) * n]);
                            ext.push(lab[s] as u8);
                        }
                        ext.extend(lab.iter().map(|&x| self.alg.conv[x] as u8));
                        ext.push(0);
                        match self.dead(&(n + 1, ext), rank - 1) {
                            Some(sub) => steps.extend(sub.iter().cloned()),
                            None => continue 'options,
                        }
                    }
                    proof = Some(steps);
                    break;
                }
            }
        }
        if proof.is_none() && n >= 2 {
            for t in 0..n {
                let keep: Vec<usize> = (0..n).filter(|&x| x != t).collect();
                let sub: Vec<u8> = keep.iter().flat_map(|&x| keep.iter().map(move |&y| net[x * n + y])).collect();
                if let Some(sub) = self.dead(&(n - 1, sub), rank) {
                    let mut steps = vec![vec![t]];
                    steps.extend(sub.iter().cloned());
                    proof = Some(steps);
                    break;
                }
            }
        }
        let proof = proof.map(Rc::new);
        if !self.exhausted {
            self.memo.insert(key, proof.clone());
        }
        proof
    }
}

fn find_refutation(alg: &Algebra) -> Option<Cert> {
    // the search for lemmas is fast and complete for each number of pebbles, so that when it
    // finds nothing there is no refutation by steps either
    if (4..=6).all(|pebbles| lemmas_with(alg, pebbles).is_none()) {
        return None;
    }
    for pebbles in 4..=6 {
        let mut refuter = Refuter { alg, pebbles, memo: HashMap::new(), exhausted: false };
        for rank in 0..=8 {
            let proof = refuter.dead(&(1, vec![0]), rank);
            if refuter.exhausted {
                return None;
            }
            if let Some(proof) = proof {
                if std::env::var_os("CERTGEN_TIMES").is_some() {
                    eprintln!("refutation with {pebbles} pebbles: {} networks", refuter.memo.len());
                }
                return Some(Cert::Refutation { steps: proof.to_vec() });
            }
        }
    }
    None
}

// -------------------------------------------------------------------------------------------
// Refutations by lemmas

struct Bits(Vec<u64>);

impl Bits {
    fn new(len: u64) -> Bits {
        Bits(vec![0; (len / 64 + 1) as usize])
    }

    #[inline]
    fn get(&self, i: u64) -> bool {
        self.0[(i / 64) as usize] >> (i % 64) & 1 == 1
    }

    #[inline]
    fn set(&mut self, i: u64) {
        self.0[(i / 64) as usize] |= 1 << (i % 64);
    }
}

/// The number that codes a network on `m` points without repeated points: its labels above the
/// diagonal are the digits.
fn net_code(alg: &Algebra, m: usize, net: &[u8]) -> u64 {
    let mut code = 0;
    for i in 0..m {
        for j in i + 1..m {
            code = code * (alg.k as u64 - 1) + (net[i * m + j] as u64 - 1);
        }
    }
    code
}

fn net_decode(alg: &Algebra, m: usize, mut code: u64) -> Vec<u8> {
    let mut net = vec![0; m * m];
    for i in (0..m).rev() {
        for j in (i + 1..m).rev() {
            let d = (code % (alg.k as u64 - 1)) as usize + 1;
            code /= alg.k as u64 - 1;
            net[i * m + j] = d as u8;
            net[j * m + i] = alg.conv[d] as u8;
        }
    }
    net
}

/// The network on the points `pts` of a network on `m` points.
fn subnet(m: usize, net: &[u8], pts: &[usize]) -> Vec<u8> {
    pts.iter().flat_map(|&x| pts.iter().map(move |&y| net[x * m + y])).collect()
}

/// The smallest code of a network isomorphic to `net`, with the points of `net` that form it.
fn canonical(alg: &Algebra, m: usize, net: &[u8]) -> (u64, Vec<usize>) {
    permutations(m).into_iter().map(|q| (net_code(alg, m, &subnet(m, net, &q)), q)).min().unwrap()
}

fn add_point(alg: &Algebra, m: usize, net: &[u8], lab: &[usize]) -> Vec<u8> {
    let mut ext = Vec::with_capacity((m + 1) * (m + 1));
    for s in 0..m {
        ext.extend_from_slice(&net[s * m..(s + 1) * m]);
        ext.push(lab[s] as u8);
    }
    ext.extend(lab.iter().map(|&x| alg.conv[x] as u8));
    ext.push(0);
    ext
}

/// A refutation by lemmas that uses networks with at most `pebbles` points: the networks with
/// fewer points that occur in no representation are found in rounds, up to isomorphism.
fn lemmas_with(alg: &Algebra, pebbles: usize) -> Option<Vec<Lemma>> {
    type Key = (usize, u64);
    let top = pebbles - 1;
    let base = alg.k as u64 - 1;
    let size = |m: usize| base.checked_pow((m * m.saturating_sub(1) / 2) as u32).filter(|&x| x < 1 << 34);
    size(top)?;
    let refuter = Refuter { alg, pebbles, memo: HashMap::new(), exhausted: false };
    // the consistent networks on `m` points, and one network of each isomorphism class
    let mut nets: Vec<Vec<u64>> = vec![vec![], vec![0]];
    for m in 2..=top {
        let mut codes = Vec::new();
        for &code in &nets[m - 1] {
            let net = net_decode(alg, m - 1, code);
            let mut labs = Vec::new();
            fn search(alg: &Algebra, m: usize, net: &[u8], lab: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
                let t = lab.len();
                if t == m {
                    out.push(lab.clone());
                    return;
                }
                for x in alg.div() {
                    if (0..t).all(|s| alg.ok(net[s * m + t] as usize, x, lab[s])) {
                        lab.push(x);
                        search(alg, m, net, lab, out);
                        lab.pop();
                    }
                }
            }
            search(alg, m - 1, &net, &mut Vec::new(), &mut labs);
            codes.extend(labs.iter().map(|lab| net_code(alg, m, &add_point(alg, m - 1, &net, lab))));
        }
        nets.push(codes);
    }
    let mut reps: Vec<Vec<u64>> = vec![vec![]; top + 1];
    for m in 1..=top {
        let perms = permutations(m);
        let mut seen = Bits::new(size(m)?);
        for &code in &nets[m] {
            if !seen.get(code) {
                let net = net_decode(alg, m, code);
                let orbit = perms.iter().map(|q| net_code(alg, m, &subnet(m, &net, q)));
                reps[m].push(orbit.inspect(|&c| seen.set(c)).min().unwrap());
            }
        }
    }
    // `dead[m]` holds the networks on `m` points that contain a network known to occur in no
    // representation; `found` holds the round and the cycle for the classes found directly
    let mut dead: Vec<Bits> = (0..=top).map(|m| Bits::new(size(m).unwrap())).collect();
    let mut found: HashMap<Key, (usize, (usize, usize, usize, usize))> = HashMap::new();
    let mut round = 0;
    while !dead[1].get(0) {
        round += 1;
        let mut newly = Vec::new();
        for m in 1..=top {
            for &code in &reps[m] {
                if dead[m].get(code) {
                    continue;
                }
                let network = (m, net_decode(alg, m, code));
                let cycle = refuter.defects(&network).into_iter().find(|&d| {
                    refuter.extensions(&network, d).iter().all(|lab| {
                        let ext = add_point(alg, m, &network.1, lab);
                        if m < top {
                            dead[m + 1].get(net_code(alg, m + 1, &ext))
                        } else {
                            (0..m).any(|t| {
                                let pts: Vec<usize> = (0..=m).filter(|&x| x != t).collect();
                                dead[m].get(net_code(alg, m, &subnet(m + 1, &ext, &pts)))
                            })
                        }
                    })
                });
                if let Some(cycle) = cycle {
                    newly.push(((m, code), cycle));
                }
            }
        }
        if newly.is_empty() {
            return None;
        }
        for &((m, code), cycle) in &newly {
            found.insert((m, code), (round, cycle));
            let net = net_decode(alg, m, code);
            for q in permutations(m) {
                dead[m].set(net_code(alg, m, &subnet(m, &net, &q)));
            }
        }
        for m in 2..=top {
            for &code in &nets[m] {
                if !dead[m].get(code) {
                    let net = net_decode(alg, m, code);
                    let contains = (0..m).any(|t| {
                        let pts: Vec<usize> = (0..m).filter(|&x| x != t).collect();
                        dead[m - 1].get(net_code(alg, m - 1, &subnet(m, &net, &pts)))
                    });
                    if contains {
                        dead[m].set(code);
                    }
                }
            }
        }
    }
    // the lemmas that the network on a single point depends on, with the copies they use
    let mut used: HashMap<Key, Vec<(Key, Vec<usize>)>> = HashMap::new();
    let mut todo: Vec<Key> = vec![(1, 0)];
    while let Some(key) = todo.pop() {
        if used.contains_key(&key) {
            continue;
        }
        let (m, code) = key;
        let (round, cycle) = found[&key];
        let network = (m, net_decode(alg, m, code));
        let mut copies = Vec::new();
        for lab in refuter.extensions(&network, cycle) {
            let ext = add_point(alg, m, &network.1, &lab);
            // the copies of earlier lemmas in the extension, smallest first
            let mut masks: Vec<usize> = (1..1usize << (m + 1)).collect();
            masks.sort_by_key(|mask| mask.count_ones());
            let mut options = masks.iter().filter_map(|mask| {
                let pts: Vec<usize> = (0..=m).filter(|x| mask >> x & 1 == 1).collect();
                if pts.len() > top {
                    return None;
                }
                let (c, q) = canonical(alg, pts.len(), &subnet(m + 1, &ext, &pts));
                let dep = (pts.len(), c);
                let earlier = found.get(&dep).is_some_and(|&(r, _)| r < round);
                earlier.then(|| (dep, q.iter().map(|&x| pts[x]).collect::<Vec<usize>>()))
            });
            let first = options.next().expect("an extension without a copy of a lemma");
            let copy = if used.contains_key(&first.0) {
                first
            } else {
                options.find(|(dep, _)| used.contains_key(dep)).unwrap_or(first)
            };
            todo.push(copy.0);
            copies.push(copy);
        }
        used.insert(key, copies);
    }
    let mut order: Vec<Key> = used.keys().copied().collect();
    order.sort_by_key(|key| (found[key].0, *key));
    let index: HashMap<Key, usize> = order.iter().enumerate().map(|(i, &key)| (key, i)).collect();
    // each network is renumbered so that the edge to witness is on its first points: the
    // enumeration of the extensions, which the Lean checker repeats, then fails early
    let renumbering = |&(m, code): &Key| -> Vec<usize> {
        let (i, j, _, _) = found[&(m, code)].1;
        let mut points = vec![i];
        if j != i {
            points.push(j);
        }
        points.extend((0..m).filter(|&x| x != i && x != j));
        points
    };
    let lemmas = order.iter().map(|key| {
        let &(m, code) = key;
        let old = net_decode(alg, m, code);
        let points = renumbering(key);
        let position = |x: usize| if x == m { m } else { points.iter().position(|&y| y == x).unwrap() };
        let (i, j, a, b) = found[key].1;
        // the extensions in the old numbering, each with its copy, sorted in the new numbering
        let mut by: Vec<(Vec<usize>, Vec<usize>)> = refuter
            .extensions(&(m, old.clone()), (i, j, a, b))
            .into_iter()
            .zip(&used[key])
            .map(|(lab, (dep, pts))| {
                let dep_points = renumbering(dep);
                let copy = dep_points.iter().map(|&x| position(pts[x]));
                (points.iter().map(|&x| lab[x]).collect(), std::iter::once(index[dep]).chain(copy).collect())
            })
            .collect();
        by.sort();
        Lemma {
            net: points
                .iter()
                .map(|&x| points.iter().map(|&y| old[x * m + y].to_string()).collect())
                .collect(),
            cycle: vec![position(i), position(j), a, b],
            by: by.into_iter().map(|(_, copy)| copy).collect(),
        }
    });
    Some(lemmas.collect())
}

/// A refutation by lemmas with at most `most` pebbles.
fn find_lemmas(alg: &Algebra, most: usize) -> Option<Cert> {
    // `CERTGEN_PEBBLES` raises the number of pebbles for an experiment
    let most = std::env::var("CERTGEN_PEBBLES").ok().and_then(|x| x.parse().ok()).unwrap_or(most);
    // with more than 7 pebbles the game of `game.rs` is played, which gives a refutation in chunks
    (4..=most.min(6))
        .find_map(|pebbles| lemmas_with(alg, pebbles))
        .map(|lemmas| Cert::Lemmas { lemmas })
        .or_else(|| if most == 7 { lemmas_with(alg, 7).map(|lemmas| Cert::Lemmas { lemmas }) } else { None })
        .or_else(|| if most >= 8 { crate::pebbles::find(alg, most) } else { None })
}

// -------------------------------------------------------------------------------------------

/// What a search can refer to.
#[derive(Default)]
struct Known {
    /// The non-representable algebras of the catalog that already have a certificate, by type
    /// and canonical form: the position in the type, and the cycles.
    refuted: HashMap<(usize, usize), HashMap<Cycles, (usize, Cycles)>>,
    /// The same for the representable algebras that already have a certificate.
    represented: HashMap<(usize, usize), HashMap<Cycles, (usize, Cycles)>>,
    /// The association schemes of `schemes.json`, by type and canonical form of their algebra:
    /// the name, the algebra and the table.
    schemes: HashMap<(usize, usize), HashMap<Cycles, (String, Algebra, Table)>>,
}

type Cycles = Vec<(usize, usize, usize)>;

/// The schemes of `schemes.json`, which is next to the catalog.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Schemes {
    #[serde(rename = "source")]
    _source: String,
    schemes: Vec<Scheme>,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Scheme {
    symm: usize,
    nsymm: usize,
    order: usize,
    no: usize,
    rows: Vec<String>,
}

fn load_schemes(path: &Path) -> HashMap<(usize, usize), HashMap<Cycles, (String, Algebra, Table)>> {
    let mut out: HashMap<(usize, usize), HashMap<Cycles, (String, Algebra, Table)>> = HashMap::new();
    let Ok(text) = std::fs::read_to_string(path) else { return out };
    let data: Schemes = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    for scheme in data.schemes {
        let (s, n) = (scheme.symm, scheme.nsymm);
        let table: Table =
            scheme.rows.iter().map(|r| r.chars().map(|c| c.to_digit(10).unwrap() as usize).collect()).collect();
        let size = table.len();
        assert!(size == scheme.order && table.iter().all(|r| r.len() == size), "a scheme is not square");
        // the algebra of the scheme, with its atoms named as in `Algebra::new`
        let symm: Vec<String> = (0..s).map(|i| ((b'a' + i as u8) as char).to_string()).collect();
        let nsymm: Vec<String> = (0..n).map(|i| ((b'p' + i as u8) as char).to_string()).collect();
        let names = Algebra::new(&symm, &nsymm, &[]).names;
        let mut cycles: BTreeSet<String> = BTreeSet::new();
        for i in 0..size {
            for j in 0..size {
                for z in 0..size {
                    let (a, b, c) = (table[i][z], table[z][j], table[i][j]);
                    if a * b * c != 0 {
                        cycles.insert(format!("{}{}{}", names[a], names[b], names[c]));
                    }
                }
            }
        }
        let alg = Algebra::new(&symm, &nsymm, &cycles.into_iter().collect::<Vec<_>>());
        assert!(is_table(&alg, &table), "the scheme {} of order {} is not a representation", scheme.no, scheme.order);
        let name = format!("AS({}, {})", scheme.order, scheme.no);
        out.entry((s, n)).or_default().entry(canonical_cycles(&alg, &automorphisms(s, n))).or_insert((name, alg, table));
    }
    out
}

/// A decomposition as an extension of two algebras that are known to be representable.
fn find_extension(alg: &Algebra, known: &Known) -> Option<Cert> {
    // the position of a part in the catalog, and the atom of `alg` of each atom of that algebra
    let locate = |(s, n, part, atoms): &Part| -> Option<([usize; 3], Vec<usize>)> {
        let perms = automorphisms(*s, *n);
        let (index, cycles) = known.represented.get(&(*s, *n))?.get(&canonical_cycles(part, &perms))?;
        let triples = part.triples();
        let f = perms.iter().find(|f| {
            let mut image: Vec<_> = triples.iter().map(|&(r, u, t)| (f[r], f[u], f[t])).collect();
            image.sort();
            image == *cycles
        })?;
        let mut map = vec![0; atoms.len()];
        for (code, &atom) in atoms.iter().enumerate() {
            map[f[code]] = atom;
        }
        Some(([*s, *n, *index], map))
    };
    extensions(alg).iter().find_map(|[a, b]| {
        let (first, first_atoms) = locate(a)?;
        let (second, second_atoms) = locate(b)?;
        Some(Cert::Extension { first, second, first_atoms, second_atoms })
    })
}

/// A representation by an association scheme of `schemes.json`.
fn find_scheme(alg: &Algebra, known: &Known) -> Option<Cert> {
    let (s, n) = ((1..alg.k).filter(|&x| alg.conv[x] == x).count(), (1..alg.k).filter(|&x| alg.conv[x] > x).count());
    let perms = automorphisms(s, n);
    let (name, scheme, table) = known.schemes.get(&(s, n))?.get(&canonical_cycles(alg, &perms))?;
    let mut target = alg.triples();
    target.sort();
    let triples = scheme.triples();
    let f = perms.iter().find(|f| {
        let mut image: Vec<_> = triples.iter().map(|&(r, u, t)| (f[r], f[u], f[t])).collect();
        image.sort();
        image == target
    })?;
    let table: Table = table.iter().map(|row| row.iter().map(|&x| f[x]).collect()).collect();
    assert!(is_table(alg, &table));
    Some(Cert::Table { group: name.clone(), rows: table.iter().map(|r| digits(r)).collect() })
}

/// A subalgebra that is known not to be representable.
fn find_subalgebra(alg: &Algebra, known: &Known) -> Option<Cert> {
    for (s, n, sub, map) in subalgebras(alg) {
        let perms = automorphisms(s, n);
        let Some((index, cycles)) = known.refuted.get(&(s, n)).and_then(|m| m.get(&canonical_cycles(&sub, &perms)))
        else {
            continue;
        };
        // an isomorphism from the subalgebra to the algebra of the catalog
        let triples = sub.triples();
        let f = perms
            .iter()
            .find(|f| {
                let mut image: Vec<_> = triples.iter().map(|&(r, u, t)| (f[r], f[u], f[t])).collect();
                image.sort();
                image == *cycles
            })
            .unwrap();
        return Some(Cert::Subalgebra { symm: s, nsymm: n, index: *index, map: map.iter().map(|&x| f[x]).collect() });
    }
    None
}

/// A search for a certificate of an algebra, given what is known and the number of pebbles for
/// the refutations by lemmas.
type Finder = fn(&Algebra, &Known, usize) -> Option<Cert>;

/// Search for the missing certificates and store them in the catalog file.
pub fn run(path: &Path, redo: bool, all: bool) {
    let mut catalog = Catalog::load(path);
    if redo {
        for entry in &mut catalog.types {
            for alg in &mut entry.algebras {
                if all || alg.pebbles.is_none() {
                    alg.cert = None;
                }
            }
        }
    }
    let positive: [(&str, Finder); 12] = [
        ("table", |alg, _, _| find_table(alg)),
        ("strategy", |alg, _, _| find_strategy(alg)),
        ("refinement", |alg, _, _| find_refinement(alg)),
        ("valuation", |alg, _, _| find_valuation(alg)),
        ("extension", |alg, known, _| find_extension(alg, known)),
        ("table", |alg, _, _| find_large_table(alg)),
        ("table", |alg, known, _| find_scheme(alg, known)),
        ("tree", |alg, _, _| find_tree(alg)),
        ("node", |alg, _, _| find_node(alg)),
        ("level", |alg, _, _| find_level(alg)),
        ("circle", |alg, _, _| find_circle(alg)),
        ("model", |alg, _, _| find_model(alg)),
    ];
    let negative: [(&str, Finder); 3] = [
        ("subalgebra", |alg, known, _| find_subalgebra(alg, known)),
        ("refutation", |alg, _, _| find_refutation(alg)),
        ("lemmas", |alg, _, pebbles| find_lemmas(alg, pebbles)),
    ];
    // `CERTGEN_FINDERS=strategy,extension` restricts a run to some kinds of certificates, which is
    // meant for trying a new one: the committed catalog is the result of an unrestricted run
    let only: Option<Vec<String>> =
        std::env::var("CERTGEN_FINDERS").ok().map(|x| x.split(',').map(str::to_string).collect());
    let allowed = |kind: &str| only.as_ref().is_none_or(|kinds| kinds.iter().any(|k| k == kind));
    let positive: Vec<(&str, Finder)> = positive.into_iter().filter(|(kind, _)| allowed(kind)).collect();
    let negative: Vec<(&str, Finder)> = negative.into_iter().filter(|(kind, _)| allowed(kind)).collect();
    let both: Vec<(&str, Finder)> = positive.iter().chain(&negative).copied().collect();
    let threads = std::env::var("CERTGEN_THREADS")
        .ok()
        .and_then(|x| x.parse().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |x| x.get()));
    let mut missing = Vec::new();
    // the algebras with fewer atoms come first, since a certificate can refer to a subalgebra
    let mut sizes: Vec<usize> = catalog.types.iter().map(|t| 1 + t.symm.len() + 2 * t.nsymm.len()).collect();
    sizes.sort();
    sizes.dedup();
    for size in sizes {
        let mut known = Known {
            refuted: HashMap::new(),
            represented: HashMap::new(),
            schemes: load_schemes(&path.with_file_name("schemes.json")),
        };
        for entry in &catalog.types {
            let (s, n) = (entry.symm.len(), entry.nsymm.len());
            let perms = automorphisms(s, n);
            for (i, alg) in entry.algebras.iter().enumerate() {
                let of_type = match alg.lean() {
                    Status::NonRepresentable => known.refuted.entry((s, n)).or_default(),
                    Status::Representable => known.represented.entry((s, n)).or_default(),
                    Status::Unproved => continue,
                };
                let a = Algebra::new(&entry.symm, &entry.nsymm, &alg.cycles);
                let mut cycles = a.triples();
                cycles.sort();
                of_type.insert(canonical_cycles(&a, &perms), (i + 1, cycles));
            }
        }
        // the algebras to search for, in the order of the catalog
        let mut tasks: Vec<(usize, usize, Algebra, &[(&str, Finder)], usize, usize, usize)> = Vec::new();
        for (t, entry) in catalog.types.iter().enumerate() {
            if 1 + entry.symm.len() + 2 * entry.nsymm.len() != size {
                continue;
            }
            for (i, alg) in entry.algebras.iter().enumerate() {
                if alg.cert.is_some() {
                    continue;
                }
                let finders: &[(&str, Finder)] = match alg.literature {
                    Literature::Representable => &positive,
                    Literature::NonRepresentable => &negative,
                    Literature::Open | Literature::NotFound => &both,
                };
                let (s, n) = (entry.symm.len(), entry.nsymm.len());
                let pebbles = alg.pebbles.unwrap_or(6);
                tasks.push((t, i, Algebra::new(&entry.symm, &entry.nsymm, &alg.cycles), finders, s, n, pebbles));
            }
        }
        // the searches are independent, and their results do not depend on the number of threads;
        // the certificates found so far are written to the file every few seconds
        let next = std::sync::atomic::AtomicUsize::new(0);
        let running = std::sync::atomic::AtomicUsize::new(threads.max(1));
        let results: std::sync::Mutex<Vec<Option<Option<(&str, Cert)>>>> =
            std::sync::Mutex::new((0..tasks.len()).map(|_| None).collect());
        let times = std::env::var_os("CERTGEN_TIMES").is_some();
        let mut found: Vec<Option<&str>> = vec![None; tasks.len()];
        let mut stored = vec![false; tasks.len()];
        std::thread::scope(|scope| {
            for _ in 0..threads.max(1) {
                scope.spawn(|| {
                    loop {
                        let j = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some((s, n, i, alg, finders, pebbles)) =
                            tasks.get(j).map(|t| (t.4, t.5, t.1, &t.2, t.3, t.6))
                        else {
                            break;
                        };
                        let mut result = None;
                        for (kind, find) in finders {
                            let start = std::time::Instant::now();
                            let cert = find(alg, &known, pebbles);
                            if times {
                                let outcome = if cert.is_some() { "found" } else { "nothing" };
                                eprintln!(
                                    "type ({s}, {n}) algebra {}: {kind}: {outcome} in {:.1} s",
                                    i + 1,
                                    start.elapsed().as_secs_f64()
                                );
                            }
                            if let Some(cert) = cert {
                                result = Some((*kind, cert));
                                break;
                            }
                        }
                        results.lock().unwrap()[j] = Some(result);
                    }
                    running.fetch_sub(1, std::sync::atomic::Ordering::SeqCst);
                });
            }
            loop {
                let done = running.load(std::sync::atomic::Ordering::SeqCst) == 0;
                let mut changed = false;
                {
                    let mut results = results.lock().unwrap();
                    for (j, result) in results.iter_mut().enumerate() {
                        if stored[j] {
                            continue;
                        }
                        if let Some(outcome) = result.take() {
                            stored[j] = true;
                            if let Some((kind, cert)) = outcome {
                                found[j] = Some(kind);
                                catalog.types[tasks[j].0].algebras[tasks[j].1].cert = Some(cert);
                                changed = true;
                            }
                        }
                    }
                }
                if changed || done {
                    catalog.dump(path);
                }
                if done {
                    break;
                }
                std::thread::sleep(std::time::Duration::from_secs(5));
            }
        });
        for (task, kind) in tasks.iter().zip(found) {
            let (t, i, s, n) = (task.0, task.1, task.4, task.5);
            match kind {
                Some(kind) => {
                    println!("type ({s}, {n}) algebra {}: {kind}", i + 1);
                    if catalog.types[t].algebras[i].disagrees() {
                        println!("  warning: this contradicts the literature");
                    }
                }
                None => {
                    println!("type ({s}, {n}) algebra {}: nothing found", i + 1);
                    missing.push(format!("type ({s}, {n}) algebra {}", i + 1));
                }
            }
        }
    }
    println!("without a certificate: {}", if missing.is_empty() { "none".to_string() } else { missing.join(", ") });
}
