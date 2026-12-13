//! In 1041, fix x b x'. A point y in an exterior block has one of nine
//! profiles (xy,x'y). Track which profiles and which edges occur, without
//! any bound on the sizes or the number of blocks.
use super::close;
use anyhow::Result;
use std::fmt::Write;
use Request::*;
pub(super) mod transpose;

type I = i32;
const P: std::ops::Range<I> = 0..9;
const H: std::ops::Range<I> = 0..3;

const SHIFTED: I = 0x5dfbafe;
fn ok(table: I, a: I, b: I, c: I) -> bool {
    (table >> (9 * a + 3 * b + c)) & 1 != 0
}
fn coord(p: I, d: I) -> I {
    if d == 0 {
        p / 3
    } else {
        p % 3
    }
}
fn link(table: I, p: I, q: I, h: I) -> bool {
    ok(table, p / 3, h, q / 3) && ok(table, p % 3, h, q % 3)
}
fn v(i: I, p: I) -> I {
    1 + 9 * i + p
}
fn e(i: I, j: I, p: I, q: I, h: I) -> I {
    37 + (((i * 4 + j) * 9 + p) * 9 + q) * 3 + h
}
fn name(x: I) -> String {
    let t = x.abs() - 1;
    let a = t - 36;
    let atom = if t < 36 {
        format!("V M b{} {}", t / 9, t % 9)
    } else {
        format!(
            "E M b{} b{} {} {} {}",
            a / 972,
            a / 243 % 4,
            a / 27 % 9,
            a / 3 % 9,
            a % 3
        )
    };
    if x > 0 {
        atom
    } else {
        format!("¬ {atom}")
    }
}
fn ne(i: I, j: I) -> String {
    if i < j {
        format!("n{i}{j}")
    } else {
        format!("n{j}{i}.symm")
    }
}
fn choices(i: I, j: I, p: I, d: I, h: I, a: I) -> Vec<I> {
    P.filter(|&q| link(SHIFTED, p, q, h) && coord(q, d) == a)
        .map(|q| e(i, j, p, q, h))
        .collect()
}
type Rows = Vec<(Vec<I>, String)>;
fn frame(n: I, table: I) -> Rows {
    let mut rows = vec![];
    let mut add = |xs, t| rows.push((xs, t));
    for i in 0..n {
        for d in 0..2 {
            for a in H {
                add(
                    P.filter(|&p| coord(p, d) == a).map(|p| v(i, p)).collect(),
                    format!("onto M b{i} {d} {a}"),
                );
            }
        }
        for j in 0..n {
            if i == j {
                continue;
            }
            let ij = ne(i, j);
            for p in P {
                for h in H {
                    let mut row = vec![-v(i, p)];
                    row.extend(
                        P.filter(|&q| link(table, p, q, h))
                            .map(|q| e(i, j, p, q, h)),
                    );
                    add(row, format!("see M {ij} {p} {h}"));
                }
                for q in P {
                    let mut row = vec![-v(i, p), -v(j, q)];
                    row.extend(
                        H.filter(|&h| link(table, p, q, h))
                            .map(|h| e(i, j, p, q, h)),
                    );
                    if i < j {
                        add(row, format!("join M {ij} {p} {q}"));
                    }
                    for h in H.filter(|&h| link(table, p, q, h)) {
                        let edge = e(i, j, p, q, h);
                        add(
                            vec![-edge, v(i, p)],
                            format!("left M b{i} b{j} {p} {q} {h}"),
                        );
                        add(
                            vec![-edge, e(j, i, q, p, (3 - h) % 3)],
                            format!("flip M {ij} {p} {q} {h}"),
                        );
                        if i > j {
                            continue;
                        }
                        for k in 0..n {
                            if k == i || k == j {
                                continue;
                            }
                            for w in P {
                                // A third point with profile w forces a compatible
                                // pair of edges. Each vertex cover gives one clause.
                                let targets = |a| {
                                    H.filter(|&b| {
                                        link(table, p, w, a)
                                            && link(table, q, w, b)
                                            && ok(table, h, b, a)
                                    })
                                    .fold(0, |m, b| m | (1 << b))
                                };
                                for aa in 0..8 {
                                    let bb = H
                                        .filter(|a| aa >> a & 1 == 0)
                                        .fold(0, |m, a| m | targets(a));
                                    if (0..3).any(|a| aa >> a & 1 != 0 && targets(a) & !bb == 0) {
                                        continue;
                                    }
                                    let mut row = vec![-edge, -v(k, w)];
                                    row.extend(
                                        H.filter(|a| aa >> a & 1 != 0).map(|a| e(i, k, p, w, a)),
                                    );
                                    row.extend(
                                        H.filter(|b| bb >> b & 1 != 0).map(|b| e(j, k, q, w, b)),
                                    );
                                    add(
                                        row,
                                        format!(
                                            "tip M {ij} {} {} {p} {q} {w} {h} {aa} {bb} rfl",
                                            ne(i, k),
                                            ne(j, k)
                                        ),
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    rows
}

#[derive(Copy, Clone)]
enum Request {
    Cover(I),
    Need(I, I, I, I, I),
}
// Each cut on three exterior blocks specifies a request. If the
// blocks do not supply it, a fourth exterior block must do so.
// The additional hypotheses use signed profile numbers ±(9*i+p+1).
const CUTS: &[(Request, &[I])] = &[
    (Need(0, 3, 0, 0, 0), &[2, 18]),
    (Need(1, 1, 1, 0, 0), &[9, 13]),
    (Need(1, 2, 1, 0, 0), &[1, 16]),
    (Cover(2), &[7, 10]),
    (Cover(6), &[3, 10]),
    (Cover(2), &[1, -7]),
    (Cover(6), &[1, -3]),
    (Need(0, 0, 1, 2, 1), &[-3, -7]),
    (Cover(8), &[2, 13]),
    (Need(1, 4, 1, 1, 0), &[1, 10]),
    (Need(2, 3, 1, 0, 2), &[1, 10]),
    (Need(2, 8, 0, 2, 2), &[1, 10]),
    (Need(0, 5, 1, 0, 0), &[1, 12]),
    (Need(0, 0, 0, 2, 0), &[12]),
    (Need(1, 4, 0, 1, 0), &[-2, -3]),
    (Need(1, 6, 0, 0, 0), &[-2, -3]),
    (Need(0, 2, 0, 2, 0), &[1]),
    (Cover(4), &[10]),
    (Need(2, 4, 0, 1, 1), &[10]),
    (Need(1, 4, 0, 0, 0), &[10]),
    (Need(2, 8, 1, 2, 2), &[10]),
    (Cover(2), &[1]),
    (Need(0, 5, 1, 0, 0), &[1]),
];
fn assumptions(r: Request, extra: &[I], blocks: [I; 3]) -> Vec<I> {
    let mut out = vec![];
    if let Need(i, p, ..) = r {
        out.push(v(blocks[i as usize], p));
    }
    for (j, &b) in blocks.iter().enumerate() {
        match r {
            Cover(p) => out.push(-v(b, p)),
            Need(i, p, d, h, a) if i != j as I => out.extend(
                choices(blocks[i as usize], b, p, d, h, a)
                    .iter()
                    .map(|x| -x),
            ),
            _ => (),
        }
    }
    for &x in extra {
        let t = x.abs() - 1;
        out.push(x.signum() * v(blocks[(t / 9) as usize], t % 9));
    }
    out
}

fn prove(out: &mut String, base: &Rows, id: usize) -> Result<()> {
    let mut roots = base.clone();
    let n = if id == CUTS.len() { 3 } else { 4 };
    let mut statement = String::new();
    let mut args = vec![];
    let mut apply = String::new();
    let hyps = if let Some(&(r, extra)) = CUTS.get(id) {
        write!(statement, "private theorem cut{id}")?;
        let mut first = 0;
        let mut steps = String::new();
        match r {
            Cover(p) => {
                writeln!(apply, "  obtain ⟨b3, hit⟩ := cover M {p}")?;
                roots.push((vec![v(3, p)], "positive hit".into()));
            }
            Need(i, p, d, h, a) => {
                writeln!(
                    apply,
                    "  obtain ⟨b3, n{i}3, hit⟩ := need M {d} {h} {a} {p} rfl a0"
                )?;
                first = 1;
                roots.push((choices(i, 3, p, d, h, a), "hit".into()));
            }
        }
        for j in 0..3 {
            let count = match r {
                Cover(_) => 1,
                Need(i, ..) if i == j => continue,
                Need(i, p, d, h, a) => choices(i, j, p, d, h, a).len(),
            };
            writeln!(steps, "  have n{j}3 : b{j} ≠ b3 := by")?;
            writeln!(steps, "    intro eq; rw [← eq] at hit")?;
            if matches!(r, Cover(_)) {
                writeln!(steps, "    exact a{first} hit")?;
            } else {
                writeln!(
                    steps,
                    "    exact hit {}",
                    (first..first + count)
                        .map(|z| format!("a{z}"))
                        .collect::<Vec<_>>()
                        .join(" ")
                )?;
            }
            first += count;
        }
        apply.push_str(&steps);
        assumptions(r, extra, [0, 1, 2])
    } else {
        write!(statement,"set_option maxHeartbeats 2000000 in\n-- The final resolution proof uses all the intermediate cuts.\ntheorem noCommon")?;
        vec![v(0, 0)]
    };
    writeln!(out,"\n{statement} (M : Frame X B) {{b0 b1 b2 : B}} (n01 : b0 ≠ b1) (n02 : b0 ≠ b2)\n    (n12 : b1 ≠ b2) :")?;
    for (j, &x) in hyps.iter().enumerate() {
        writeln!(out, "    {} →", name(x))?;
        args.push(format!("a{j}"));
        roots.push((
            vec![x],
            if x < 0 {
                format!("a{j}")
            } else {
                format!("positive a{j}")
            },
        ));
    }
    write!(out, "    False := by\n  intro {}\n{apply}", args.join(" "))?;
    for (t, &(r, extra)) in CUTS.iter().take(id).enumerate() {
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    if i == j || i == k || j == k {
                        continue;
                    }
                    let row = assumptions(r, extra, [i, j, k])
                        .into_iter()
                        .map(|x| -x)
                        .collect();
                    roots.push((
                        row,
                        format!("cut{t} M {} {} {}", ne(i, j), ne(i, k), ne(j, k)),
                    ));
                }
            }
        }
    }
    let text = close(roots)?;
    out.push_str(&text);
    Ok(())
}
pub(super) fn generate() -> Result<String> {
    let four = frame(4, SHIFTED);
    let three = frame(3, SHIFTED);
    let mut out = String::from(
        r#"/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module
public import Solution.Theory.Blocks.Frame
meta import Solution.Theory.RA79.ClauseProof

/-!
# Three distinct exterior blocks in 1041

Generated by `certgen blocks`. Each intermediate lemma forces a witness
into the named blocks by deriving a contradiction if it lies in a new block.
-/

@[expose] public section
namespace RACatalog.S2N1.Blocks.Many
variable {X B : Type}
-- Resolution chains are printed one per line.
set_option linter.style.longLine false
set_option linter.unusedVariables false
"#,
    );
    for id in 0..=CUTS.len() {
        prove(&mut out, if id == CUTS.len() { &three } else { &four }, id)?;
    }
    out.push_str("\nend RACatalog.S2N1.Blocks.Many\n");
    Ok(out)
}
