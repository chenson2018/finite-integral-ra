//! Profile clauses for 1020. A second pair of points in a single exterior
//! block gives another description of the same remaining two blocks.
use super::{close, coord, e, frame, link, ne, v, Rows, I, P};
use anyhow::{Context, Result};
use std::fmt::Write;
use Step::*;

const PLAIN: I = 0x7cf7aef;
const SECOND: I = 4000;
const JOINT: I = 8000;

#[derive(Clone, Copy)]
enum Step {
    Cover(I),
    Need(I, I, I, I),
    Turn(I, I),
}
// Signed assumptions ±(9*block+profile+1) in addition to those from the step.
// All steps apply with the blocks permuted, the pair exchanged and arrows reversed.
const STEPS: &[(Step, &[I])] = &[
    (Need(3, 1, 2, 0), &[-1, -23]),
    (Cover(4), &[-8, -24]),
    (Cover(4), &[-6, 20]),
    (Cover(4), &[13, 20]),
    (Need(0, 0, 2, 1), &[4, 11]),
    (Need(1, 1, 1, 2), &[3, 16]),
    (Need(1, 1, 1, 2), &[-1, 3]),
    (Need(1, 1, 2, 1), &[-3, 13]),
    (Need(3, 0, 1, 1), &[2, -19]),
    (Need(7, 1, 0, 0), &[]),
    (Cover(0), &[16, 26]),
    (Cover(6), &[12, 27]),
    (Cover(6), &[-10, -22]),
    (Cover(6), &[-15, -19]),
    (Cover(6), &[21, -27]),
    (Turn(0, 5), &[2, 22]),
    (Turn(0, 5), &[7, -19]),
    (Turn(0, 5), &[4, -10]),
    (Turn(0, 5), &[15, 22]),
    (Turn(0, 5), &[-18, 24]),
    (Turn(0, 5), &[-10, 26]),
    (Turn(0, 1), &[13, 15]),
    (Turn(0, 1), &[-16, 22]),
    (Need(1, 0, 0, 1), &[6, 16]),
    (Turn(3, 8), &[-10, -11]),
    (Turn(0, 4), &[11, -23]),
    (Turn(0, 4), &[15, 26]),
    (Turn(0, 4), &[15, 22]),
    (Need(7, 0, 0, 1), &[]),
    (Turn(1, 2), &[21, -23]),
    (Turn(1, 2), &[-14, 25]),
    (Need(3, 0, 1, 1), &[]),
    (Turn(4, 7), &[]),
];

fn neg(p: I) -> I {
    (3 - p) % 3
}
fn perm(p: I, s: bool, r: bool) -> I {
    let f = |x| if s { neg(x) } else { x };
    3 * f(coord(p, I::from(r))) + f(coord(p, I::from(!r)))
}
fn targets(p: I, d: I, h: I, a: I) -> Vec<I> {
    P.filter(|&q| link(PLAIN, p, q, h) && coord(q, d) == a)
        .collect()
}
fn assumptions(t: Step, extra: &[I]) -> Vec<I> {
    let mut row = match t {
        Cover(p) => (0..3).map(|b| -v(b, p)).collect(),
        Need(p, d, h, a) => {
            let mut xs = vec![v(0, p)];
            for j in [1, 2] {
                xs.extend(targets(p, d, h, a).iter().map(|&q| -v(j, q)));
            }
            xs
        }
        Turn(u, w) => vec![v(0, u), v(0, w)],
    };
    row.extend(extra);
    row
}
fn unpack(x: I) -> (I, I) {
    let t = x.abs() - 1;
    (t / 9, t % 9)
}
fn joint(i: I, z: I, t: I) -> I {
    JOINT + 81 * i + 9 * z + t
}
fn paired(rows: &mut Rows, u: I, w: I) {
    let orig = |d| 3 * neg(coord(u, d)) + neg(coord(w, d));
    rows.push((vec![SECOND + v(0, orig(0))], "T.origX".into()));
    rows.push((vec![SECOND + v(0, orig(1))], "T.origY".into()));
    let works = |z, t| link(PLAIN, u, z, t / 3) && link(PLAIN, w, z, t % 3);
    for j in [1, 2] {
        for z in P {
            let mut xs = vec![-v(j, z)];
            xs.extend(P.filter(|&t| works(z, t)).map(|t| joint(j, z, t)));
            rows.push((xs, format!("T.project n0{j} {z}")));
            let mut ys = vec![-SECOND - v(j, z)];
            ys.extend(P.filter(|&t| works(t, z)).map(|t| joint(j, t, z)));
            rows.push((ys, format!("T.projectOther n0{j} {z}")));
            for t in P.filter(|&t| works(z, t)) {
                let a = joint(j, z, t);
                for (edge, term) in [
                    (e(0, j, u, z, t / 3), "fst"),
                    (e(0, j, w, z, t % 3), "snd"),
                    (SECOND + e(0, j, orig(0), t, z / 3), "fstOther"),
                    (SECOND + e(0, j, orig(1), t, z % 3), "sndOther"),
                ] {
                    rows.push((vec![-a, edge], format!("T.{term} n0{j} {z} {t}")));
                }
            }
        }
    }
}

fn prior(id: usize, n: I) -> Rows {
    let mut rows = vec![];
    for (idx, &(step, extra)) in STEPS.iter().take(id).enumerate() {
        let pattern = assumptions(step, extra);
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    if i == j || i == k || j == k {
                        continue;
                    }
                    for s in [false, true] {
                        for r in [false, true] {
                            let row = pattern
                                .iter()
                                .map(|&x| {
                                    let (b, p) = unpack(x);
                                    -x.signum() * v([i, j, k][b as usize], perm(p, s, r))
                                })
                                .collect();
                            rows.push((
                                row,
                                format!(
                                    "sym{idx} R {} {} {} {s} {r}",
                                    ne(i, j),
                                    ne(i, k),
                                    ne(j, k)
                                ),
                            ));
                        }
                    }
                }
            }
        }
    }
    rows
}
fn second(base: &Rows) -> Rows {
    base.iter()
        .map(|(row, term)| {
            let clause = row.iter().map(|&x| x + x.signum() * SECOND).collect();
            // The two frames share blocks 1 and 2. Block 0 of the new
            // frame is the block containing the original reference pair.
            let t = term
                .split(' ')
                .map(|arg| {
                    let (a, suffix) = arg
                        .strip_suffix(".symm")
                        .map_or((arg, ""), |a| (a, ".symm"));
                    let new = match a {
                        "R" => "T.other",
                        "R.view" => "T.other.view",
                        "b0" => "T.orig",
                        "b1" => "(T.shared n01)",
                        "b2" => "(T.shared n02)",
                        "n01" => "(T.orig_ne n01)",
                        "n02" => "(T.orig_ne n02)",
                        "n12" => "(T.shared_ne n01 n02 n12)",
                        _ => a,
                    };
                    format!("{new}{suffix}")
                })
                .collect::<Vec<_>>()
                .join(" ");
            (clause, t)
        })
        .collect()
}
fn setup(t: Step, rows: &mut Rows) -> Result<String> {
    let mut out = String::new();
    match t {
        Turn(u, w) => {
            writeln!(
                out,
                "  obtain ⟨T⟩ := rectangle (by decide : ({u} : Profile) ≠ {w}) a0 a1"
            )?;
            paired(rows, u, w);
        }
        Cover(p) => {
            writeln!(out, "  obtain ⟨b3, hit⟩ := cover R.view {p}")?;
            for j in 0..3 {
                writeln!(out,"  have n{j}3 : b{j} ≠ b3 := by\n    intro eq; rw [← eq] at hit; exact a{j} hit")?;
            }
            rows.push((vec![v(3, p)], "positive hit".into()));
        }
        Need(p, d, h, a) => {
            writeln!(
                out,
                "  obtain ⟨b3, n03, hit⟩ := need R.view {d} {h} {a} {p} rfl a0"
            )?;
            let qs = targets(p, d, h, a);
            let mut start = 1;
            for j in [1, 2] {
                writeln!(
                    out,
                    "  have n{j}3 : b{j} ≠ b3 := by\n    intro eq; rw [← eq] at hit"
                )?;
                writeln!(out, "    exact hit")?;
                for i in start..start + qs.len() {
                    writeln!(out, "      (fun h => a{i} (R.target h))")?;
                }
                start += qs.len();
            }
            rows.push((qs.iter().map(|&q| e(0, 3, p, q, h)).collect(), "hit".into()));
        }
    }
    Ok(out)
}
fn prove(out: &mut String, three: &Rows, four: &Rows, other: &Rows, id: usize) -> Result<()> {
    let last = id == STEPS.len();
    let step = STEPS.get(id).map(|x| x.0);
    let turn = matches!(step, Some(Turn(..)));
    let n = if last || turn { 3 } else { 4 };
    let mut rows = if n == 3 { three.clone() } else { four.clone() };
    let prev = prior(id, n);
    if turn {
        rows.extend_from_slice(other);
        rows.extend(second(&prev));
    }
    rows.extend(prev);
    let mut proof = String::new();
    let hyps = if let Some(&(t, extra)) = STEPS.get(id) {
        proof = setup(t, &mut rows)?;
        assumptions(t, extra)
    } else {
        vec![v(0, 1)]
    };
    let bind =
        "(R : Pair X) {b0 b1 b2 : R.Block}\n    (n01 : b0 ≠ b1) (n02 : b0 ≠ b2) (n12 : b1 ≠ b2)";
    for sym in [false, true] {
        let head = if last {
            "theorem noMixed".into()
        } else if sym {
            format!("private theorem sym{id}")
        } else {
            format!("private theorem cut{id}")
        };
        let sr = if sym { " (s r : Bool)" } else { "" };
        let mut decl = format!("{head} {bind}{sr} :\n");
        for (i, &x) in hyps.iter().enumerate() {
            let (j, p) = unpack(x);
            let val = if sym {
                format!("(perm s r {p})")
            } else {
                p.to_string()
            };
            let sign = if x < 0 { "¬ " } else { "" };
            writeln!(decl, "    {sign}V R.view b{j} {val} →")?;
            if !sym {
                rows.push((
                    vec![x],
                    if x > 0 {
                        format!("positive a{i}")
                    } else {
                        format!("a{i}")
                    },
                ));
            }
        }
        writeln!(decl, "    False := by")?;
        if sym {
            writeln!(out,"\n{decl}  simpa only [move_iff] using cut{id} (R.change s r)\n    (R.move_ne s r n01) (R.move_ne s r n02) (R.move_ne s r n12)")?;
        } else {
            let text = close(std::mem::take(&mut rows)).with_context(|| format!("rule {id}"))?;
            if text.len() > 3000 {
                write!(out,"\nset_option maxHeartbeats 5000000 in\n-- Replay resolution on the profiles of the reference pairs.")?;
            }
            let args = (0..hyps.len())
                .map(|i| format!("a{i}"))
                .collect::<Vec<_>>()
                .join(" ");
            write!(out, "\n{decl}  intro {args}\n{proof}{text}")?;
            if last {
                break;
            }
        }
    }
    Ok(())
}
pub(in crate::blocks) fn generate() -> Result<String> {
    let mut out = String::from(
        r#"/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module
public import Solution.Theory.Blocks.Transpose
meta import Solution.Theory.RA79.ClauseProof

/-!
# Ruling out a third exterior block in 1020

Generated by `certgen blocks`. Each cut applies to three arbitrary exterior
blocks. We can introduce a fourth block to supply a missing witness, or
read the same blocks from a second pair of reference points.
-/

@[expose] public section
namespace RACatalog.S2N1.Blocks.Pair
open Many
variable {X : Type}
set_option linter.style.longLine false
set_option linter.unusedVariables false
"#,
    );
    let base = |n| {
        frame(n, PLAIN)
            .into_iter()
            .map(|(row, t)| (row, t.replace(" M ", " R.view ")))
            .collect::<Rows>()
    };
    let three = base(3);
    let four = base(4);
    let other = second(&three);
    for id in 0..=STEPS.len() {
        prove(&mut out, &three, &four, &other, id)?;
    }
    out.push_str("\nend RACatalog.S2N1.Blocks.Pair\n");
    Ok(out)
}
