//! Profile restrictions for a chart with three blocks. We derive, up to
//! symmetry, a sequence of positive clauses on the 18 two-anchor profiles.
//! A third anchor can be chosen independently for each required witness.
use super::close;
use anyhow::{Context, Result};
use std::fmt::Write;

type I = i32;
type Rows = Vec<(Vec<I>, String)>;
type Probe = (I, I, I, I);
const H: std::ops::Range<I> = 0..3;
const U: std::ops::Range<I> = 0..18;

fn ok(a: I, b: I, c: I) -> bool {
    a == b || a == c || b == c
}
fn coord(u: I, i: I) -> I {
    if i == 0 {
        u / 3 % 3
    } else {
        u % 3
    }
}
fn link(u: I, v: I, h: I) -> bool {
    u / 9 != v / 9 && (0..2).all(|i| ok(coord(u, i), coord(v, i), h))
}
fn occ(u: I) -> I {
    1 + u
}
fn edge(u: I, v: I, h: I) -> I {
    19 + 3 * (18 * u + v) + h
}
fn seen(j: I, u: I, a: I) -> I {
    1000 + 54 * j + 3 * u + a
}
fn neg(a: I) -> I {
    (3 - a) % 3
}
fn law(u: I, v: I) -> String {
    format!("law{u}x{v}")
}
fn base() -> Rows {
    let mut out = vec![];
    let mut add = |xs, t| out.push((xs, t));
    for a in H {
        for b in H {
            add(
                vec![occ(3 * a + b), occ(9 + 3 * neg(a) + neg(b))],
                format!("cover M {a} {b}"),
            );
        }
    }
    for s in 1..=2 {
        for i in 0..2 {
            for a in H {
                let row = U
                    .filter(|&u| u / 9 + 1 == s && coord(u, i) == a)
                    .map(occ)
                    .collect();
                add(row, format!("onto M {s} {i} {a} (by decide)"));
            }
        }
    }
    for u in U {
        for i in 0..2 {
            for a in H {
                for b in H.filter(|&b| ok(a, b, coord(u, i))) {
                    let mut row = vec![-occ(u)];
                    row.extend(
                        U.filter(|&v| link(u, v, b) && coord(v, i) == a)
                            .map(|v| edge(u, v, b)),
                    );
                    add(row, format!("across M {u} {i} {a} {b} rfl"));
                }
            }
        }
        for v in U.filter(|&v| u / 9 != v / 9) {
            if u < v {
                let mut row = vec![-occ(u), -occ(v)];
                row.extend(H.filter(|&h| link(u, v, h)).map(|h| edge(u, v, h)));
                add(row, format!("meet M {u} {v} (by decide)"));
            }
            for h in H.filter(|&h| link(u, v, h)) {
                add(vec![-edge(u, v, h), occ(u)], format!("left M {u} {v} {h}"));
                add(
                    vec![-edge(u, v, h), edge(v, u, h)],
                    format!("reverse M {u} {v} {h}"),
                );
            }
        }
    }
    out
}

const ARBITRARY: Probe = (-1, 0, 0, 0);

// A triple profile is a pair profile u and one more hue a.
// Produce the clause consequences of adjoining a given third anchor.
fn refine(out: &mut Rows, j: I, probe: Probe, prior: &[(I, I)], last: bool) {
    let mut add = |xs, t| out.push((xs, t));
    let t = |u, a| seen(j, u, a);
    let name = if last {
        "T".to_string()
    } else if probe == ARBITRARY {
        "(extra M)".to_string()
    } else {
        let (u, v, a, b) = probe;
        for h in H.filter(|&h| link(u, v, h) && ok(a, b, h)) {
            let args = format!("M {u} {v} {a} {b} {h} (by decide) rfl rfl");
            add(vec![-edge(u, v, h), t(u, a)], format!("needL {args}"));
            add(vec![-edge(u, v, h), t(v, b)], format!("needR {args}"));
        }
        format!("(probe M {u} {v} {a} {b})")
    };
    let read = |u, a, i| if i == 2 { a } else { coord(u, i) };
    let triples = || U.flat_map(|u| H.map(move |a| (u, a)));
    for u in U {
        if !last {
            let mut row = vec![-occ(u)];
            row.extend(H.map(|a| t(u, a)));
            add(row, format!("refinePoint {name} {u}"));
        }
        for a in H {
            if !last {
                add(vec![-t(u, a), occ(u)], format!("back {name} {u} {a}"));
            }
            for i in H {
                for l in H {
                    for h in H.filter(|&h| ok(l, h, read(u, a, i))) {
                        let mut row = vec![-t(u, a)];
                        row.extend(
                            triples()
                                .filter(|&(v, b)| {
                                    link(u, v, h) && ok(a, b, h) && read(v, b, i) == l
                                })
                                .map(|(v, b)| t(v, b)),
                        );
                        add(row, format!("request {name} {u} {a} {i} {l} {h} rfl"));
                    }
                }
            }
            for (v, b) in triples().filter(|&(v, b)| (u, a) < (v, b)) {
                if u / 9 != v / 9 {
                    if !(0..3).any(|h| link(u, v, h) && ok(a, b, h)) {
                        add(
                            vec![-t(u, a), -t(v, b)],
                            format!("clash {name} {u} {v} {a} {b} (by decide) rfl"),
                        );
                    }
                } else if last {
                    for l in H {
                        for r in H {
                            let mut row = vec![-t(u, a), -t(v, b)];
                            row.extend(
                                triples()
                                    .filter(|&(w, c)| {
                                        link(u, w, l) && link(v, w, r) && ok(a, c, l) && ok(b, c, r)
                                    })
                                    .map(|(w, c)| t(w, c)),
                            );
                            add(
                                row,
                                format!("joint T comp {u} {v} {a} {b} {l} {r} rfl (by decide)"),
                            );
                        }
                    }
                }
            }
        }
    }
    for &(u, v) in prior {
        for i in 0..2 {
            let row = [u, v]
                .into_iter()
                .take(if u == v { 1 } else { 2 })
                .flat_map(|p| {
                    U.filter(move |&q| p / 9 == q / 9 && coord(p, 0) == coord(q, i))
                        .map(move |q| t(q, p % 3))
                })
                .collect();
            let lift = if u == v { "liftOne" } else { "liftRule" };
            add(row, format!("{lift} {name} {i} (@{} V)", law(u, v)));
        }
    }
}

// The first five cuts only need two-anchor profile facts. Later cuts use
// probes (u,v,a,b). A cross edge between profiles u and v may require
// a third anchor with hues a and b to these two points.
const CUTS: &[(I, I, &[Probe])] = &[
    (0, 1, &[]),
    (1, 2, &[]),
    (1, 4, &[]),
    (1, 7, &[]),
    (4, 5, &[]),
    (
        0,
        0,
        &[(1, 14, 1, 1), (1, 9, 1, 1), (1, 9, 1, 2), (1, 9, 0, 1)],
    ),
    (4, 4, &[(0, 9, 2, 1), (0, 11, 2, 2), ARBITRARY]),
    (
        1,
        6,
        &[
            (5, 11, 0, 1),
            (5, 11, 0, 0),
            (5, 11, 0, 2),
            (5, 12, 0, 2),
            (7, 16, 0, 0),
            (2, 16, 2, 0),
            (2, 12, 0, 0),
            (3, 16, 1, 0),
        ],
    ),
    (
        1,
        5,
        &[(6, 12, 1, 2), (0, 16, 1, 0), (2, 10, 0, 1), (2, 11, 1, 2)],
    ),
    (1, 15, &[(3, 11, 0, 0)]),
    (1, 16, &[(5, 11, 0, 1), (2, 9, 0, 1), (2, 11, 2, 0)]),
    (1, 14, &[(2, 10, 1, 2)]),
    (5, 7, &[(1, 16, 2, 0)]),
    (5, 5, &[(1, 16, 2, 0), (2, 12, 0, 0)]),
    (1, 10, &[(0, 9, 1, 2), (0, 9, 2, 1)]),
    (1, 12, &[(0, 10, 1, 1)]),
    (1, 1, &[(3, 11, 0, 0), (2, 10, 1, 2)]),
];

fn prove(out: &mut String, prior: &mut Vec<(I, I)>, u: I, v: I, qs: &[Probe]) -> Result<()> {
    let mut roots = base();
    roots.push((vec![-occ(u)], "miss".to_string()));
    if u != v {
        roots.push((vec![-occ(v)], "absent".to_string()));
    }
    for &(a, b) in prior.iter() {
        if a == b {
            roots.push((vec![occ(a)], format!("single (@{} V) M", law(a, b))));
        } else {
            roots.push((vec![occ(a), occ(b)], format!("{} M", law(a, b))));
        }
    }
    for (j, &probe) in qs.iter().enumerate() {
        refine(&mut roots, j as I, probe, prior, false);
    }
    let text = close(roots).with_context(|| format!("cut {u} {v}"))?;

    let thm = law(u, v);
    if text.len() > 3000 {
        write!(out,"\nset_option maxHeartbeats 3000000 in\n-- Replay the resolution proof over the third-point profiles.")?;
    }
    writeln!(
        out,
        "\nprivate theorem {thm} : Rule V {u} {v} := by\n  intro M miss {}",
        if u == v { "_" } else { "absent" }
    )?;
    out.push_str(&text);
    for g in 0..8 {
        let (r, s, t) = (g & 1 != 0, g & 2 != 0, g & 4 != 0);
        let perm = |p| {
            let c = |i| if s { neg(coord(p, i)) } else { coord(p, i) };
            9 * ((p / 9) ^ I::from(t)) + 3 * c(I::from(r)) + c(I::from(!r))
        };
        let (a, b) = (perm(u), perm(v));
        if prior.contains(&(a, b)) || prior.contains(&(b, a)) {
            continue;
        }
        prior.push((a, b));
        if g != 0 {
            writeln!(
                out,
                "\nprivate theorem {} : Rule V {a} {b} :=\n  rename {r} {s} {t} (@{thm} V)",
                law(a, b)
            )?;
        }
    }
    Ok(())
}

pub(super) fn generate() -> Result<String> {
    let mut out = String::from(
        r#"/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module

public import Solution.Theory.Blocks.Three
import Mathlib.Tactic.FinCases
meta import Solution.Theory.RA79.ClauseProof

/-!
# Eliminating the three-block chart

Generated by `certgen blocks`. The first deductions force all two-point
profiles to occur. The final contradiction uses a third point.
-/

@[expose] public section
namespace RACatalog.S2N1.Blocks.Three
variable {V : Type}
-- The generator prints one resolution chain per line.
set_option linter.style.longLine false
"#,
    );
    let mut prior = Vec::new();
    for a in H {
        for b in H {
            let (u, v) = (3 * a + b, 9 + 3 * neg(a) + neg(b));
            writeln!(
                out,
                "\nprivate theorem {} : Rule V {u} {v} := fun M => cover M {a} {b}",
                law(u, v)
            )?;
            prior.push((u, v));
        }
    }
    for &(u, v, qs) in CUTS {
        prove(&mut out, &mut prior, u, v, qs)?;
    }

    let mut roots = vec![];
    refine(
        &mut roots,
        0,
        ARBITRARY,
        &U.map(|u| (u, u)).collect::<Vec<_>>(),
        true,
    );
    for u in U {
        roots.push((
            H.map(|a| seen(0, u, a)).collect(),
            format!("refinePoint T {u} (full M {u})"),
        ));
    }
    let text = close(roots)?;

    writeln!(
        out,
        "\nprivate theorem full : Full V := by\n  intro M u\n  by_contra n\n  fin_cases u"
    )?;
    for u in U {
        writeln!(out, "  · exact {} M n n", law(u, u))?;
    }
    writeln!(
        out,
        "\nprivate theorem finish {{M : Pair V}} (T : Third M) (comp : Complete M) : False := by"
    )?;
    out.push_str(&text);
    writeln!(out,"\ntheorem impossible {{d : H → H}} (R : Three d V) : False := by\n  obtain ⟨x, y, _, hx, hy, _, n, _⟩ := (shift R 0).three 0\n  exact finish (extra (anchors _ x y hx hy n)) (complete full R)\n\nend RACatalog.S2N1.Blocks.Three")?;
    Ok(out)
}
