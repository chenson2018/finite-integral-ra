//! Certificates of representability by patches, which `Solution/Theory/Patches.lean` checks.
//!
//! A representation on the natural numbers is built one step at a time by attaching finite
//! patches of new points to a network of *fine atoms*, so that each cycle on each pair of points
//! gets a witness. The certificate (`Cert::Patches`) has these fields:
//!
//! * `description`: the construction in words, for the documentation of the Lean theorem.
//! * `fine` (optional): the fine atoms, as an atom structure in the format of the catalog
//!   (`symm`, `nsymm`, `cycles`: the triangles of fine atoms that may occur) with the atom `map`
//!   of the algebra of each of them. It need only be lawful, not associative. Without it the fine
//!   atoms are the atoms of the algebra, with its cycles.
//! * `witnessed`: the demands that every network of the construction keeps witnessed, as strings
//!   `cab` of digits: every pair labelled by the fine atom `c` has a witness `z` whose edges from
//!   the first point and to the second have the atoms `a` and `b` of the algebra.
//! * `tiles`: the patches. A patch is attached to a pair `(x, y)` with the fine atom `chord`; it
//!   has the new points `0`, `1`, ... with the fine atoms `inside` among them (rows of digits), and
//!   the fine atom from its new point `i` to an old point whose fine atoms from `x` and `y` are `p`
//!   and `q` is digit `p * m + q` of `rows[i]`, where `m` is the number of fine atoms. The digits
//!   for the pairs `(p, q)` that do not occur (`(chord, q, p)` is not a fine triangle) do not
//!   matter, and are `0`. A pair that occurs is *skipped* when its digit in `rows[0]` is `0`: the
//!   patch may then be attached only where no old point has that pair, which plans allow only at
//!   their first operation, on `(x, y)` or `(y, x)`, for pairs of old points that would witness
//!   the cycle of the plan (the plan is used only when there is no witness yet). The first patch
//!   has the chord `0`, skips nothing and is used to make the network larger.
//! * `seeds`: the admitted triples `cpq` of fine atoms (digits): to witness a cycle on a pair
//!   `(x, y)` with the fine atom `c`, the construction starts from a third point `t` with the fine
//!   atoms `p` from `x` and `q` to `y`, which must be `t = x` (`p = 0`, `q = c`), or one of the
//!   witnesses of a demand kept on `c` all of whose fine atoms are admitted.
//! * `plans`: lists `[c, p, q, a, b, k1, x1, y1, k2, x2, y2, ...]`: to witness the cycle `(a, b)`
//!   from the seed `(c, p, q)`, the frame of the points `x`, `y`, `t` (numbered `0`, `1`, `2`) is
//!   extended by the patch `k1` attached to its pair `(x1, y1)`, then the patch `k2` attached to
//!   `(x2, y2)`, and so on, and a point of the final frame must witness `(a, b)` on `(0, 1)`. Every
//!   plan must work, with its key in range; a cycle without a plan must be witnessed in the seed
//!   frame itself.
//!
//! `check` decides the conditions of the Lean theorem `IntegralAtom.representable_of_patches`
//! exactly as its checks `Patches.Data.checkSpec`, `checkTile`, `checkPlan` and `checkCover` do.
//! The certificates are taken from `patches.json`, which is compiled into the program and lists
//! the certificates as found by hand or by other programs, each with the type and the position of
//! its algebra, or found by `search`: one patch for each cycle, attached to its pair, found with a
//! SAT solver, maybe skipping the pairs of witnesses.

use crate::catalog::{Algebra, Cert, Catalog, PatchTile};
use std::collections::HashMap;

/// A patch in numbers: the chord, the fine atoms among the new points, and the rows.
pub type Tile = (usize, Vec<Vec<usize>>, Vec<Vec<usize>>);

/// The certificates of patches by the converses and the cycles of their algebras.
pub type Stock = HashMap<(Vec<usize>, Vec<(usize, usize, usize)>), Cert>;

/// A certificate in numbers, with the conventions of `Patches.Data`.
pub struct Data {
    /// The number of fine atoms.
    pub m: usize,
    /// The converses of the fine atoms.
    pub conv: Vec<usize>,
    /// The fine triangles: `ok[(a * m + b) * m + c]`.
    pub ok: Vec<bool>,
    /// The atom of the algebra of each fine atom.
    pub proj: Vec<usize>,
    /// The demands kept witnessed: `hard[(c * k + a) * k + b]`.
    pub hard: Vec<bool>,
    /// The patches: the chord, the fine atoms among the new points, and the rows.
    pub tiles: Vec<Tile>,
    /// The admitted seeds: `allow[(c * m + p) * m + q]`.
    pub allow: Vec<bool>,
    /// The plans: the key `[c, p, q, a, b]` and the operations `[k, x, y]`.
    pub plans: Vec<(Vec<usize>, Vec<[usize; 3]>)>,
}

fn digit(c: char) -> Option<usize> {
    c.to_digit(36).map(|d| d as usize)
}

fn digit_row(s: &str) -> Option<Vec<usize>> {
    s.chars().map(digit).collect()
}

/// The fine atoms of a certificate: the atom structure, and the map to the atoms of the algebra.
pub fn fine_atoms(alg: &Algebra, cert: &Cert) -> Option<(Algebra, Vec<usize>)> {
    let Cert::Patches { fine, .. } = cert else { return None };
    Some(match fine {
        Some(f) => (Algebra::new(&f.symm, &f.nsymm, &f.cycles), f.map.clone()),
        None => (alg.clone(), (0..alg.k).collect()),
    })
}

/// The certificate in numbers, if it is well formed.
pub fn data(alg: &Algebra, cert: &Cert) -> Option<Data> {
    let Cert::Patches { witnessed, seeds, tiles, plans, .. } = cert else { return None };
    let (fine, proj) = fine_atoms(alg, cert)?;
    let (m, k) = (fine.k, alg.k);
    if proj.len() != m {
        return None;
    }
    let ok: Vec<bool> = (0..m * m * m).map(|i| fine.ok(i / m / m, i / m % m, i % m)).collect();
    let mut hard = vec![false; m * k * k];
    for w in witnessed {
        let d = digit_row(w)?;
        if d.len() != 3 || d[0] >= m || d[1] >= k || d[2] >= k {
            return None;
        }
        hard[(d[0] * k + d[1]) * k + d[2]] = true;
    }
    let mut allow = vec![false; m * m * m];
    for s in seeds {
        let d = digit_row(s)?;
        if d.len() != 3 || d.iter().any(|&x| x >= m) {
            return None;
        }
        allow[(d[0] * m + d[1]) * m + d[2]] = true;
    }
    let mut out_tiles = Vec::new();
    for PatchTile { chord, inside, rows } in tiles {
        let inside: Vec<Vec<usize>> = inside.iter().map(|r| digit_row(r)).collect::<Option<_>>()?;
        let rows: Vec<Vec<usize>> = rows.iter().map(|r| digit_row(r)).collect::<Option<_>>()?;
        let n = inside.len();
        if *chord >= m || rows.len() != n || inside.iter().any(|r| r.len() != n) || rows.iter().any(|r| r.len() != m * m)
        {
            return None;
        }
        out_tiles.push((*chord, inside, rows));
    }
    let mut out_plans = Vec::new();
    for plan in plans {
        if plan.len() < 5 || (plan.len() - 5) % 3 != 0 {
            return None;
        }
        let ops = plan[5..].chunks(3).map(|o| [o[0], o[1], o[2]]).collect();
        out_plans.push((plan[..5].to_vec(), ops));
    }
    Some(Data { m, conv: fine.conv.clone(), ok, proj, hard, tiles: out_tiles, allow, plans: out_plans })
}

/// A finite table of fine atoms, as in `Patches.Table`.
type Frame = Vec<Vec<usize>>;

impl Data {
    fn ok(&self, a: usize, b: usize, c: usize) -> bool {
        let m = self.m;
        a < m && b < m && c < m && self.ok[(a * m + b) * m + c]
    }

    fn conv(&self, a: usize) -> usize {
        self.conv.get(a).copied().unwrap_or(0)
    }

    fn proj(&self, a: usize) -> usize {
        self.proj.get(a).copied().unwrap_or(0)
    }

    fn hard(&self, k: usize, c: usize, a: usize, b: usize) -> bool {
        c < self.m && a < k && b < k && self.hard[(c * k + a) * k + b]
    }

    fn allow(&self, c: usize, p: usize, q: usize) -> bool {
        let m = self.m;
        c < m && p < m && q < m && self.allow[(c * m + p) * m + q]
    }

    /// The patch `t`; past the end of the list, a patch without points and with the chord `0`.
    fn tile(&self, t: usize) -> (usize, &[Vec<usize>], &[Vec<usize>]) {
        self.tiles.get(t).map_or((0, &[][..], &[][..]), |(c, ins, rows)| (*c, &ins[..], &rows[..]))
    }

    /// `Spec.Lawful`, as `Patches.Data.checkSpec`.
    pub fn check_spec(&self, alg: &Algebra) -> bool {
        let (m, k) = (self.m, alg.k);
        // `FastRef.checkLawful`
        let lawful = m >= 1
            && (0..m).all(|a| {
                self.conv(a) < m
                    && self.conv(self.conv(a)) == a
                    && (0..m).all(|c| {
                        self.ok(a, 0, c) == (c == a)
                            && self.ok(0, a, c) == (c == a)
                            && self.ok(a, c, 0) == (c == self.conv(a))
                            && (0..m).all(|b| {
                                !self.ok(a, b, c)
                                    || (self.ok(self.conv(a), c, b)
                                        && self.ok(self.conv(b), self.conv(a), self.conv(c)))
                            })
                    })
            });
        lawful
            && (0..m).all(|a| {
                let pa = self.proj(a);
                pa < k
                    && (pa == 0) == (a == 0)
                    && self.proj(self.conv(a)) == alg.conv[pa]
                    && (0..k).all(|x| {
                        (0..k).all(|y| {
                            !self.hard(k, a, x, y) || self.hard(k, self.conv(a), alg.conv[y], alg.conv[x])
                        })
                    })
                    && (0..m).all(|b| {
                        (0..m).all(|c| !self.ok(a, b, c) || alg.ok(pa, self.proj(b), self.proj(c)))
                    })
            })
            && (0..k).all(|x| (0..k).all(|y| !self.hard(k, 0, x, y)))
    }

    /// `Tile.IsOK` for the patch `t`, as `Patches.Data.checkTile`.
    pub fn check_tile(&self, k: usize, t: usize) -> bool {
        let m = self.m;
        let (c, inside, rows) = self.tile(t);
        let n = inside.len();
        let ins = |i: usize, j: usize| inside.get(i).and_then(|r| r.get(j)).copied().unwrap_or(0);
        let row = |i: usize, p: usize, q: usize| rows.get(i).and_then(|r| r.get(p * m + q)).copied().unwrap_or(0);
        let pr = |a: usize| self.proj(a);
        // the pairs that the patch uses: those that occur, without the label `0` from the point `0`
        let uses = |p: usize, q: usize| self.ok(c, q, p) && row(0, p, q) != 0;
        let pair_wit = |i: usize, j: usize, a: usize, b: usize| {
            (0..n).any(|l| pr(ins(i, l)) == a && pr(ins(l, j)) == b)
                || (pr(row(i, 0, self.conv(c))) == a && pr(self.conv(row(j, 0, self.conv(c)))) == b)
                || (pr(row(i, c, 0)) == a && pr(self.conv(row(j, c, 0))) == b)
        };
        // a demand on an old witness of a demand kept on the pair `(x, v)` or `(y, v)`
        let old = |i: usize, p: usize, q: usize, a: usize, b: usize, e: usize, first: bool| {
            (0..k).any(|g| {
                self.hard(k, e, g, b)
                    && (0..m).all(|u| {
                        (0..m).all(|v| {
                            !(uses(u, v) && pr(if first { u } else { v }) == g)
                                || (0..m).all(|h| {
                                    !(self.ok(u, h, p) && self.ok(v, h, q) && pr(h) == b) || pr(row(i, u, v)) == a
                                })
                        })
                    })
            })
        };
        let side_wit = |i: usize, p: usize, q: usize, a: usize, b: usize| {
            (0..n).any(|j| pr(ins(i, j)) == a && pr(row(j, p, q)) == b)
                || (pr(row(i, 0, self.conv(c))) == a && pr(p) == b)
                || (pr(row(i, c, 0)) == a && pr(q) == b)
                || old(i, p, q, a, b, p, true)
                || old(i, p, q, a, b, q, false)
        };
        (0..n).all(|i| {
            (0..n).all(|j| {
                let e = ins(i, j);
                e < m
                    && (e == 0) == (i == j)
                    && ins(j, i) == self.conv(e)
                    && (0..n).all(|l| self.ok(e, ins(j, l), ins(i, l)))
                    && (0..k).all(|a| (0..k).all(|b| !self.hard(k, e, a, b) || pair_wit(i, j, a, b)))
            })
        }) && (0..n).all(|i| {
            (0..m).all(|p| {
                (0..m).all(|q| {
                    let r = row(i, p, q);
                    !uses(p, q)
                        || (r < m
                            && r != 0
                            && (0..n).all(|j| self.ok(ins(i, j), row(j, p, q), r))
                            && (0..k).all(|a| (0..k).all(|b| !self.hard(k, r, a, b) || side_wit(i, p, q, a, b)))
                            && (0..m).all(|u| {
                                (0..m).all(|v| {
                                    !uses(u, v)
                                        || (0..m).all(|h| {
                                            !(self.ok(p, h, u) && self.ok(q, h, v)) || self.ok(r, h, row(i, u, v))
                                        })
                                })
                            }))
                })
            })
        })
    }

    /// The frame with the patch `t` attached to the pair `(x, y)`, as `Patches.Table.insert`.
    fn insert(&self, f: &Frame, t: usize, x: usize, y: usize) -> Frame {
        let (_, inside, rows) = self.tile(t);
        let (s, n, m) = (f.len(), inside.len(), self.m);
        let at = |i: usize, j: usize| f.get(i).and_then(|r| r.get(j)).copied().unwrap_or(0);
        let row = |i: usize, p: usize, q: usize| rows.get(i).and_then(|r| r.get(p * m + q)).copied().unwrap_or(0);
        (0..s + n)
            .map(|i| {
                (0..s + n)
                    .map(|j| match (i < s, j < s) {
                        (true, true) => f[i][j],
                        (true, false) => self.conv(row(j - s, at(x, i), at(y, i))),
                        (false, true) => row(i - s, at(x, j), at(y, j)),
                        (false, false) => inside[i - s][j - s],
                    })
                    .collect()
            })
            .collect()
    }

    /// Whether the pairs that the patch `t` skips are allowed at an operation on `(x, y)`, as
    /// `Patches.skipOK`: only at the first operation, on `(0, 1)` or `(1, 0)`, at pairs of a
    /// witness of `(a, b)` on `(0, 1)`.
    fn skip_ok(&self, t: usize, first: bool, a: usize, b: usize, x: usize, y: usize) -> bool {
        let (c, _, rows) = self.tile(t);
        let m = self.m;
        let row0 = |p: usize, q: usize| rows.first().and_then(|r| r.get(p * m + q)).copied().unwrap_or(0);
        (0..m).all(|p| {
            (0..m).all(|q| {
                !(self.ok(c, q, p) && row0(p, q) == 0)
                    || (first
                        && ((x == 0 && y == 1 && self.proj(p) == a && self.proj(self.conv(q)) == b)
                            || (x == 1 && y == 0 && self.proj(q) == a && self.proj(self.conv(p)) == b)))
            })
        })
    }

    /// Whether the operations work on the frame and give a witness of `(a, b)` on `(0, 1)`, as
    /// `Patches.testPlan`.
    fn test_plan(&self, ops: &[[usize; 3]], f: Frame, a: usize, b: usize, first: bool) -> bool {
        match ops.split_first() {
            None => (0..f.len()).any(|z| self.proj(f[0][z]) == a && self.proj(f[z][1]) == b),
            Some((&[t, x, y], rest)) => {
                x < f.len() && y < f.len() && f[x][y] == self.tile(t).0 && self.skip_ok(t, first, a, b, x, y) && {
                    let g = self.insert(&f, t, x, y);
                    self.test_plan(rest, g, a, b, false)
                }
            }
        }
    }

    /// The seeds and the plans, as `Patches.Data.checkPlans`.
    /// The plan number `i`, as `Patches.Data.checkPlan`: its key `[c, p, q, a, b]` is in range,
    /// and it works on the seed frame of `(c, p, q)` for the cycle `(a, b)`.
    pub fn check_plan(&self, k: usize, i: usize) -> bool {
        let (key, ops) = &self.plans[i];
        let (c, p, q, a, b) = (key[0], key[1], key[2], key[3], key[4]);
        let m = self.m;
        c < m && p < m && q < m && a < k && b < k && self.test_plan(ops, self.seed_frame(c, p, q), a, b, true)
    }

    fn seed_frame(&self, c: usize, p: usize, q: usize) -> Frame {
        vec![vec![0, c, p], vec![self.conv(c), 0, self.conv(q)], vec![self.conv(p), q, 0]]
    }

    /// The seeds and the cover of all cycles, as `Patches.Data.checkCover`: every cycle on an
    /// admitted seed is kept witnessed, witnessed in the seed frame, or has a plan with its key.
    pub fn check_cover(&self, alg: &Algebra) -> bool {
        let (m, k) = (self.m, alg.k);
        let (c0, ins0, rows0) = self.tile(0);
        let keys: std::collections::HashSet<&[usize]> = self.plans.iter().map(|(key, _)| &key[..]).collect();
        c0 == 0
            && !ins0.is_empty()
            && (0..m).all(|p| (0..m).all(|q| !self.ok(0, q, p) || rows0[0][p * m + q] != 0))
            && (0..m).all(|c| {
                self.allow(c, 0, c)
                    || (0..k).any(|a| {
                        (0..k).any(|b| {
                            self.hard(k, c, a, b)
                                && (0..m).all(|p| {
                                    (0..m).all(|q| {
                                        !(self.ok(p, q, c) && self.proj(p) == a && self.proj(q) == b)
                                            || self.allow(c, p, q)
                                    })
                                })
                        })
                    })
            })
            && (0..m).all(|c| {
                (0..m).all(|p| {
                    (0..m).all(|q| {
                        !self.allow(c, p, q)
                            || (0..k).all(|a| {
                                (0..k).all(|b| {
                                    !alg.ok(a, b, self.proj(c))
                                        || self.hard(k, c, a, b)
                                        || self.test_plan(&[], self.seed_frame(c, p, q), a, b, true)
                                        || keys.contains(&[c, p, q, a, b][..])
                                })
                            })
                    })
                })
            })
    }

    /// The plans and the cover.
    pub fn check_plans(&self, alg: &Algebra) -> bool {
        (0..self.plans.len()).all(|i| self.check_plan(alg.k, i)) && self.check_cover(alg)
    }
}

/// Whether the certificate passes the checks of `IntegralAtom.representable_of_patches`.
pub fn check(alg: &Algebra, cert: &Cert) -> bool {
    let Some(d) = data(alg, cert) else { return false };
    d.check_spec(alg) && (0..d.tiles.len()).all(|t| d.check_tile(alg.k, t)) && d.check_plans(alg)
}

/// The result of `check`, with the first part that fails.
pub fn explain(alg: &Algebra, cert: &Cert) -> String {
    let Some(d) = data(alg, cert) else { return "malformed".into() };
    if !d.check_spec(alg) {
        return "fails checkSpec".into();
    }
    let bad: Vec<usize> = (0..d.tiles.len()).filter(|&t| !d.check_tile(alg.k, t)).collect();
    if !bad.is_empty() {
        return format!("fails checkTile for the patches {bad:?}");
    }
    if !d.check_plans(alg) {
        return "fails checkPlans".into();
    }
    "passes".into()
}

/// The certificates of `patches.json`.
const PATCHES: &str = include_str!("../patches.json");

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Stored {
    symm: usize,
    nsymm: usize,
    index: usize,
    kind: String,
    certificate: serde_json::Value,
}

/// The certificates of `patches.json` by the converses and the cycles of their algebras, checked.
pub fn load(catalog: &Catalog) -> Stock {
    let stored: Vec<Stored> = serde_json::from_str(PATCHES).expect("patches.json");
    let mut out = HashMap::new();
    for s in stored {
        assert_eq!(s.kind, "patches", "patches.json has a certificate of another kind");
        let entry = catalog
            .types
            .iter()
            .find(|t| t.symm.len() == s.symm && t.nsymm.len() == s.nsymm)
            .expect("patches.json names a type that is not in the catalog");
        let alg = Algebra::new(&entry.symm, &entry.nsymm, &entry.algebras[s.index - 1].cycles);
        let cert = crate::catalog::patches_cert(s.certificate);
        assert!(check(&alg, &cert), "the certificate of patches.json for ({}, {}, {}) fails its check", s.symm, s.nsymm, s.index);
        out.insert((alg.conv.clone(), alg.triples()), cert);
    }
    out
}

// -------------------------------------------------------------------------------------------
// A search for patches attached to the pair of the cycle

/// One patch of `n` points with the chord `c` on the atoms of the algebra, as a SAT problem: the
/// atoms among the new points and from the new points to the old points, given by the pairs
/// `(p, q)` of atoms from `x` and `y` that occur, under the conditions of `Tile.IsOK` with the
/// demands `hard` kept witnessed. A pair of `old` may be skipped (`skip[e]`), when an old point
/// with it would already witness the cycle: its conditions are then left out, and its atoms
/// become `0`.
struct TileSat {
    solver: varisat::Solver<'static>,
    n: usize,
    /// The pairs `(p, q)` that occur at an old point.
    old: Vec<(usize, usize)>,
    /// `inside[u][z][a]` for `u < z`: the atom from `u` to `z` is `a`.
    inside: Vec<Vec<Vec<varisat::Lit>>>,
    /// `row[u][e][a]`: the atom from `u` to an old point with the pair `old[e]` is `a`.
    row: Vec<Vec<Vec<varisat::Lit>>>,
    /// `skip[e]`: the pair `old[e]` is skipped.
    skip: Vec<varisat::Lit>,
    truth: varisat::Lit,
}

impl TileSat {
    /// Without `skipping` no pair can be skipped, and the problem is the same, variable for
    /// variable, as before skipping was added, so that the certificates found stay the same.
    fn new(
        alg: &Algebra,
        c: usize,
        n: usize,
        hard: &std::collections::BTreeSet<(usize, usize, usize)>,
        skipping: bool,
    ) -> TileSat {
        use varisat::{ExtendFormula, Lit, Solver};
        let k = alg.k;
        let old: Vec<(usize, usize)> =
            (0..k).flat_map(|p| (0..k).map(move |q| (p, q))).filter(|&(p, q)| alg.ok(c, q, p)).collect();
        let x = old.iter().position(|&e| e == (0, alg.conv[c])).unwrap();
        let y = old.iter().position(|&e| e == (c, 0)).unwrap();
        let count = std::cell::Cell::new(0isize);
        let fresh = || {
            count.set(count.get() + 1);
            Lit::from_dimacs(count.get())
        };
        let truth = fresh();
        let inside: Vec<Vec<Vec<Lit>>> =
            (0..n).map(|_| (0..n).map(|_| (0..k).map(|_| fresh()).collect()).collect()).collect();
        let row: Vec<Vec<Vec<Lit>>> =
            (0..n).map(|_| (0..old.len()).map(|_| (0..k).map(|_| fresh()).collect()).collect()).collect();
        let skip: Vec<Lit> = if skipping { (0..old.len()).map(|_| fresh()).collect() } else { vec![] };
        let sk = |e: usize| skip.get(e).copied();
        let mut solver = Solver::new();
        solver.add_clause(&[truth]);
        // the points: the new points, then the old points with the pairs of `old`
        let lit = |u: usize, z: usize, a: usize| -> Option<Lit> {
            match (u < n, z < n) {
                (true, true) if u == z => (a == 0).then_some(truth),
                (true, true) if u < z => (a != 0).then(|| inside[u][z][a]),
                (true, true) => (a != 0).then(|| inside[z][u][alg.conv[a]]),
                (true, false) => (a != 0).then(|| row[u][z - n][a]),
                (false, true) => (a != 0).then(|| row[z][u - n][alg.conv[a]]),
                (false, false) => unreachable!(),
            }
        };
        let both = |a: Lit, b: Lit, solver: &mut Solver| {
            let s = fresh();
            solver.add_clause(&[!s, a]);
            solver.add_clause(&[!s, b]);
            solver.add_clause(&[s, !a, !b]);
            s
        };
        // exactly one atom for each pair, unless it is skipped
        let guarded = inside
            .iter()
            .enumerate()
            .flat_map(|(u, r)| r.iter().skip(u + 1).map(|v| (v, None)))
            .chain(row.iter().flat_map(|r| r.iter().enumerate().map(|(e, v)| (v, sk(e)))));
        for (vars, guard) in guarded {
            let mut alo: Vec<Lit> = vars[1..].to_vec();
            alo.extend(guard);
            solver.add_clause(&alo);
            solver.add_clause(&[!vars[0]]);
            for a in 1..k {
                for b in a + 1..k {
                    solver.add_clause(&[!vars[a], !vars[b]]);
                }
            }
        }
        if n == 0 {
            return TileSat { solver, n, old, inside, row, skip, truth };
        }
        // a clause about the points `pts` holds when one of their old points is skipped
        let forbid = |lits: &[Option<Lit>], pts: &[usize], solver: &mut Solver| {
            if lits.iter().all(Option::is_some) {
                let mut clause: Vec<Lit> = lits.iter().map(|l| !l.unwrap()).collect();
                clause.extend(pts.iter().filter(|&&z| z >= n).filter_map(|&z| sk(z - n)));
                clause.sort();
                clause.dedup();
                solver.add_clause(&clause);
            }
        };
        // the triangles with two or three new points
        let points = n + old.len();
        for u in 0..n {
            for z in u + 1..n {
                for w in z + 1..points {
                    for (a, b, h) in (0..k).flat_map(|a| (0..k).flat_map(move |b| (0..k).map(move |h| (a, b, h)))) {
                        if !alg.ok(a, b, h) {
                            forbid(&[lit(u, z, a), lit(z, w, b), lit(u, w, h)], &[w], &mut solver);
                        }
                    }
                }
            }
        }
        // two old points with the atom `h` between them
        for u in 0..n {
            for (e, &(p, q)) in old.iter().enumerate() {
                for (f, &(r, t)) in old.iter().enumerate().skip(e) {
                    let hs: Vec<usize> = (0..k).filter(|&h| alg.ok(p, h, r) && alg.ok(q, h, t)).collect();
                    for a in 1..k {
                        for b in 1..k {
                            if hs.iter().any(|&h| !alg.ok(a, h, b)) {
                                forbid(&[lit(u, n + e, a), lit(u, n + f, b)], &[n + e, n + f], &mut solver);
                            }
                        }
                    }
                }
            }
        }
        // the demands kept witnessed on the new edges
        for u in 0..n {
            for z in u + 1..points {
                for &(h, a, b) in hard {
                    let Some(premise) = lit(u, z, h) else { continue };
                    let mut options = vec![!premise];
                    let ends: &[usize] = if z < n { &[n + x, n + y] } else { &[] };
                    for j in (0..n).chain(ends.iter().copied()) {
                        if let (Some(l1), Some(l2)) = (lit(u, j, a), if j == z { None } else { lit(j, z, b) }) {
                            options.push(both(l1, l2, &mut solver));
                        }
                    }
                    if z >= n {
                        options.extend(sk(z - n));
                        let (p, q) = old[z - n];
                        if p == b {
                            options.extend(lit(u, n + x, a));
                        }
                        if q == b {
                            options.extend(lit(u, n + y, a));
                        }
                        // an old witness of a demand kept on the pair `(x, v)` or `(y, v)`
                        for (side, e) in [p, q].into_iter().enumerate() {
                            for g in 1..k {
                                if !hard.contains(&(e, g, b)) {
                                    continue;
                                }
                                let all: Vec<(usize, Lit)> = old
                                    .iter()
                                    .enumerate()
                                    .filter(|&(_, &(r, t))| [r, t][side] == g && alg.ok(r, b, p) && alg.ok(t, b, q))
                                    .filter_map(|(f, _)| lit(u, n + f, a).map(|l| (f, l)))
                                    .collect();
                                let s = fresh();
                                for &(f, l) in &all {
                                    let mut clause = vec![!s];
                                    clause.extend(sk(f));
                                    clause.push(l);
                                    solver.add_clause(&clause);
                                }
                                options.push(s);
                            }
                        }
                    }
                    options.sort();
                    options.dedup();
                    solver.add_clause(&options);
                }
            }
        }
        let _ = (x, y);
        TileSat { solver, n, old, inside, row, skip, truth }
    }

    /// A patch whose point `0` witnesses the cycle `(a, b)` on the chord: the atom from `x` to it
    /// is `a`, and from it to `y` is `b`. With `skipping`, it skips the pair of an old witness.
    fn solve(&mut self, alg: &Algebra, c: usize, a: usize, b: usize, skipping: bool) -> Option<PatchTile> {
        let k = alg.k;
        let x = self.old.iter().position(|&e| e == (0, alg.conv[c])).unwrap();
        let y = self.old.iter().position(|&e| e == (c, 0)).unwrap();
        if a == 0 || b == 0 {
            return None;
        }
        let w = self.old.iter().position(|&e| e == (a, alg.conv[b]));
        let mut assume = vec![self.row[0][x][alg.conv[a]], self.row[0][y][b]];
        assume.extend(self.skip.iter().enumerate().map(|(e, &l)| if skipping && Some(e) == w { l } else { !l }));
        self.solver.assume(&assume);
        if !self.solver.solve().unwrap() {
            return None;
        }
        let model: std::collections::HashSet<varisat::Lit> = self.solver.model().unwrap().into_iter().collect();
        let _ = self.truth;
        let value = |vars: &[varisat::Lit]| (1..k).find(|&a| model.contains(&vars[a])).unwrap();
        let n = self.n;
        let inside: Vec<String> = (0..n)
            .map(|u| {
                (0..n)
                    .map(|z| match u.cmp(&z) {
                        std::cmp::Ordering::Equal => 0,
                        std::cmp::Ordering::Less => value(&self.inside[u][z]),
                        std::cmp::Ordering::Greater => alg.conv[value(&self.inside[z][u])],
                    })
                    .map(|d| char::from_digit(d as u32, 36).unwrap())
                    .collect()
            })
            .collect();
        let rows: Vec<String> = (0..n)
            .map(|u| {
                (0..k * k)
                    .map(|i| {
                        self.old
                            .iter()
                            .position(|&e| e == (i / k, i % k))
                            .filter(|&e| self.skip.get(e).is_none_or(|l| !model.contains(l)))
                            .map_or(0, |e| value(&self.row[u][e]))
                    })
                    .map(|d| char::from_digit(d as u32, 36).unwrap())
                    .collect()
            })
            .collect();
        Some(PatchTile { chord: c, inside, rows })
    }
}

/// A certificate of patches with the atoms of the algebra as fine atoms, whose plans attach a
/// single patch of at most `most` points to the pair of the cycle, starting from the seed `x`.
/// The demands kept witnessed start empty; those that have no patch are added, with their
/// converses, and the search is repeated, until it succeeds, a demand on the identity would have
/// to be added, or `rounds` rounds have passed. With `skipping`, the patch for a cycle `(a, b)`
/// may skip the pair of an old witness (it is used only when there is none, at the first
/// operation), as the witness bundles of another agent do; the first patch, with the chord `0`,
/// skips nothing.
pub fn search(alg: &Algebra, most: usize, rounds: usize, skipping: bool, verbose: bool) -> Option<Cert> {
    search_from(alg, most, rounds, skipping, verbose, std::collections::BTreeSet::new())
}

/// `search`, with the demands kept witnessed starting from `hard`.
pub fn search_from(
    alg: &Algebra,
    most: usize,
    rounds: usize,
    skipping: bool,
    verbose: bool,
    mut hard: std::collections::BTreeSet<(usize, usize, usize)>,
) -> Option<Cert> {
    let k = alg.k;
    let digit = |d: usize| char::from_digit(d as u32, 36).unwrap();
    for round in 0..rounds {
        if hard.iter().any(|&(c, _, _)| c == 0) {
            if verbose {
                eprintln!("round {round}: a demand on the identity would have to be kept");
            }
            return None;
        }
        let mut tiles: Vec<PatchTile> = Vec::new();
        let mut plans: Vec<Vec<usize>> = Vec::new();
        let mut missing = Vec::new();
        for c in 0..k {
            let mut todo: Vec<(usize, usize)> = (1..k)
                .flat_map(|a| (1..k).map(move |b| (a, b)))
                .filter(|&(a, b)| alg.ok(a, b, c) && !hard.contains(&(c, a, b)))
                .collect();
            for n in 1..=most {
                if todo.is_empty() {
                    break;
                }
                let mut sat = TileSat::new(alg, c, n, &hard, skipping);
                let mut left = Vec::new();
                for (a, b) in todo {
                    // a patch found before may already witness the cycle
                    let d = |s: &str, i: usize| s.chars().nth(i).and_then(|ch| ch.to_digit(36)).unwrap() as usize;
                    // the pairs that occur and that a patch skips
                    let skipped = |t: &PatchTile| -> Vec<usize> {
                        (0..k * k).filter(|&i| alg.ok(c, i % k, i / k) && d(&t.rows[0], i) == 0).collect()
                    };
                    let have = tiles.iter().position(|t| {
                        t.chord == c
                            && skipped(t).iter().all(|&i| i == a * k + alg.conv[b])
                            && t.rows.iter().any(|r| alg.conv[d(r, alg.conv[c])] == a && d(r, c * k) == b)
                    });
                    let t = match have {
                        Some(t) => Some(t),
                        None => sat.solve(alg, c, a, b, skipping).map(|tile| {
                            tiles.push(tile);
                            tiles.len() - 1
                        }),
                    };
                    match t {
                        Some(t) => plans.push(vec![c, 0, c, a, b, t, 0, 1]),
                        None => left.push((a, b)),
                    }
                }
                todo = left;
            }
            missing.extend(todo.into_iter().map(|(a, b)| (c, a, b)));
        }
        if verbose {
            eprintln!("round {round}: {} demands kept, {} patches, {} without a patch", hard.len(), tiles.len(), missing.len());
        }
        if missing.is_empty() {
            // the first patch has the chord `0` and skips nothing
            let full = |t: &PatchTile| {
                (0..k).all(|p| !alg.ok(0, p, p) || t.rows[0].chars().nth(p * k + p) != Some('0'))
            };
            if !tiles.iter().any(|t| t.chord == 0 && full(t)) {
                let g = (1..=most).find_map(|n| {
                    let mut sat = TileSat::new(alg, 0, n, &hard, skipping);
                    (1..k).find_map(|a| sat.solve(alg, 0, a, alg.conv[a], false))
                })?;
                tiles.push(g);
            }
            let first = tiles.iter().position(|t| t.chord == 0 && full(t))?;
            tiles.swap(0, first);
            for p in &mut plans {
                p[5] = if p[5] == 0 { first } else if p[5] == first { 0 } else { p[5] };
            }
            let cert = Cert::Patches {
                description: if skipping {
                    format!(
                        "patches of at most {most} points attached to the pair of the cycle, which skip \
                         the pair of an old witness, found by the search `patches {most} skip`"
                    )
                } else {
                    format!(
                        "patches of at most {most} points attached to the pair of the cycle, found by the \
                         search `patches {most}`"
                    )
                },
                fine: None,
                witnessed: hard.iter().map(|&(c, a, b)| [c, a, b].iter().map(|&d| digit(d)).collect()).collect(),
                seeds: (0..k).map(|c| [c, 0, c].iter().map(|&d| digit(d)).collect()).collect(),
                tiles,
                plans,
            };
            assert!(check(alg, &cert), "a certificate of the search for patches fails its check");
            return Some(cert);
        }
        for (c, a, b) in missing {
            hard.insert((c, a, b));
            hard.insert((alg.conv[c], alg.conv[b], alg.conv[a]));
        }
    }
    None
}

/// A certificate as an entry of `patches.json`.
pub fn entry_json(s: usize, n: usize, index: usize, cert: &Cert) -> String {
    let Cert::Patches { description, fine, witnessed, seeds, tiles, plans } = cert else { panic!("not patches") };
    let mut c = serde_json::Map::new();
    c.insert("description".into(), description.clone().into());
    if let Some(f) = fine {
        c.insert(
            "fine".into(),
            serde_json::json!({"symm": f.symm, "nsymm": f.nsymm, "cycles": f.cycles, "map": f.map}),
        );
    }
    c.insert("witnessed".into(), serde_json::json!(witnessed));
    c.insert("seeds".into(), serde_json::json!(seeds));
    c.insert(
        "tiles".into(),
        tiles.iter().map(|t| serde_json::json!({"chord": t.chord, "inside": t.inside, "rows": t.rows})).collect(),
    );
    c.insert("plans".into(), serde_json::json!(plans));
    serde_json::to_string(&serde_json::json!({"symm": s, "nsymm": n, "index": index, "kind": "patches", "certificate": c}))
        .unwrap()
}

// -------------------------------------------------------------------------------------------
// Variants of stored certificates for other algebras

/// The certificates of `patches.json` with their types and algebras.
pub fn stored(catalog: &Catalog) -> Vec<(usize, usize, usize, Algebra, Cert)> {
    let stored: Vec<Stored> = serde_json::from_str(PATCHES).expect("patches.json");
    stored
        .into_iter()
        .map(|s| {
            let entry = catalog.types.iter().find(|t| t.symm.len() == s.symm && t.nsymm.len() == s.nsymm).unwrap();
            let alg = Algebra::new(&entry.symm, &entry.nsymm, &entry.algebras[s.index - 1].cycles);
            (s.symm, s.nsymm, s.index, alg, crate::catalog::patches_cert(s.certificate))
        })
        .collect()
}

/// The plans for a certificate whose other fields are given: for every admitted seed and every
/// cycle that is not kept witnessed, the first sequence of at most `depth` operations, each
/// attaching a patch to a pair of the seed or of the points that the previous operation added,
/// after which a point witnesses the cycle.
fn find_plans(alg: &Algebra, d: &Data, depth: usize) -> Option<Vec<Vec<usize>>> {
    let (m, k) = (d.m, alg.k);
    let mut plans = Vec::new();
    for (c, p, q) in (0..m).flat_map(|c| (0..m).flat_map(move |p| (0..m).map(move |q| (c, p, q)))) {
        if !d.allow(c, p, q) {
            continue;
        }
        let mut need: Vec<(usize, usize)> = (0..k)
            .flat_map(|a| (0..k).map(move |b| (a, b)))
            .filter(|&(a, b)| alg.ok(a, b, d.proj(c)) && !d.hard(k, c, a, b))
            .collect();
        let frame = vec![vec![0, c, p], vec![d.conv(c), 0, d.conv(q)], vec![d.conv(p), q, 0]];
        let witnessed = |f: &Frame, a: usize, b: usize| (0..f.len()).any(|z| d.proj(f[0][z]) == a && d.proj(f[z][1]) == b);
        need.retain(|&(a, b)| !witnessed(&frame, a, b));
        // breadth first, so that the plans are as short as possible
        let mut level: Vec<(Frame, Vec<usize>, usize)> = vec![(frame, vec![], 0)];
        for _ in 0..depth {
            if need.is_empty() {
                break;
            }
            let mut next = Vec::new();
            for (f, ops, from) in &level {
                let points: Vec<usize> = (0..3).chain(*from..f.len()).collect();
                for t in 0..d.tiles.len() {
                    for &x in &points {
                        for &y in &points {
                            if f[x][y] != d.tiles[t].0 {
                                continue;
                            }
                            let g = d.insert(f, t, x, y);
                            let mut o = ops.clone();
                            o.extend([t, x, y]);
                            need.retain(|&(a, b)| {
                                if witnessed(&g, a, b) {
                                    let mut plan = vec![c, p, q, a, b];
                                    plan.extend(&o);
                                    plans.push(plan);
                                    false
                                } else {
                                    true
                                }
                            });
                            next.push((g, o, f.len().max(3)));
                        }
                    }
                }
            }
            level = next;
        }
        if !need.is_empty() {
            return None;
        }
    }
    Some(plans)
}

/// A certificate for the algebra made from a certificate of patches of another algebra: its
/// atoms of the algebra are renamed by `perm`, its fine triangles are restricted to those that
/// project to cycles of the algebra, and the plans are searched for again.
pub fn adapt(alg: &Algebra, source: &Algebra, cert: &Cert, perm: &[usize]) -> Option<Cert> {
    let Cert::Patches { description, witnessed, seeds, tiles, .. } = cert else { return None };
    let (fine, map) = fine_atoms(source, cert)?;
    let map: Vec<usize> = map.iter().map(|&x| perm[x]).collect();
    if (0..fine.k).any(|x| alg.conv[map[x]] != map[fine.conv[x]]) {
        return None;
    }
    let cycles: Vec<String> = fine
        .triples()
        .into_iter()
        .filter(|&(a, b, c)| a * b * c != 0 && alg.ok(map[a], map[b], map[c]))
        .map(|(a, b, c)| format!("{}{}{}", fine.names[a], fine.names[b], fine.names[c]))
        .collect();
    let symm: Vec<String> = (1..fine.k).filter(|&x| fine.conv[x] == x).map(|x| fine.names[x].clone()).collect();
    let nsymm: Vec<String> = (1..fine.k).filter(|&x| fine.conv[x] == x + 1).map(|x| fine.names[x].clone()).collect();
    let digit = |x: usize| char::from_digit(x as u32, 36).unwrap();
    let witnessed: Vec<String> = witnessed
        .iter()
        .map(|w| {
            let d: Vec<usize> = w.chars().map(|ch| ch.to_digit(36).unwrap() as usize).collect();
            [digit(d[0]), digit(perm[d[1]]), digit(perm[d[2]])].iter().collect()
        })
        .collect();
    let mut out = Cert::Patches {
        description: description.clone(),
        fine: Some(Box::new(crate::catalog::Fine { symm, nsymm, cycles, map })),
        witnessed,
        seeds: seeds.clone(),
        tiles: tiles.clone(),
        plans: vec![],
    };
    let d = data(alg, &out)?;
    if !d.check_spec(alg) || !(0..d.tiles.len()).all(|t| d.check_tile(alg.k, t)) {
        return None;
    }
    let found = find_plans(alg, &d, 3)?;
    if let Cert::Patches { plans, .. } = &mut out {
        *plans = found;
    }
    check(alg, &out).then_some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The stored certificates pass, and fail when a label inside a patch is changed, a demand
    /// kept witnessed is left out, or the plans are left out.
    #[test]
    fn stored_and_changed() {
        let catalog = Catalog::load(&crate::catalog::default_path());
        for (_, _, index, alg, cert) in stored(&catalog) {
            assert!(check(&alg, &cert), "{index}");
            let Cert::Patches { tiles, witnessed, plans, .. } = &cert else { unreachable!() };
            let mut changed = cert.clone();
            if let Cert::Patches { tiles: t, .. } = &mut changed {
                // a label `1` between a new point and itself
                t[1].inside[0].replace_range(0..1, "1");
            }
            assert!(!check(&alg, &changed), "{index}: a changed patch passes");
            let mut changed = cert.clone();
            if let Cert::Patches { witnessed: w, .. } = &mut changed {
                w.pop();
            }
            assert!(witnessed.is_empty() || !check(&alg, &changed), "{index}: a demand fewer passes");
            let mut changed = cert.clone();
            if let Cert::Patches { plans: p, .. } = &mut changed {
                p.clear();
            }
            assert!(!check(&alg, &changed), "{index}: passes without plans");
            let _ = (tiles, plans);
        }
    }
}
