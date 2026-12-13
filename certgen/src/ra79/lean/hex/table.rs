//! Classify the probes by their labels against a fixed six-cycle.
use super::*;

fn index(v: usize, i: usize) -> i32 {
    (10000 + (v - 15) * 8 + i) as i32
}

fn pair(a: &mut Proof, s: &Sample) {
    let e = edge(s.side.len());
    for (v, m) in [(15, 8), (16, 6)] {
        a.add(
            format!("one{m} i{v}"),
            &(0..m).map(|i| index(v, i)).collect::<Vec<_>>(),
        );
        for i in 0..m {
            if s.side[v] != SIDE[i] {
                let ne = if SIDE[i] == 2 {
                    "(neqB k)"
                } else {
                    "(Ne.symm (neqB k))"
                };
                a.add(format!("wrong{m} t{v} {i} {ne}"), &[-index(v, i)]);
            } else {
                let name = if v == 15 { "inRow" } else { "inRow6" };
                for (j, &d) in T[i].iter().enumerate() {
                    a.add(
                        format!("{name} g{v}.2 {i} {j}"),
                        &[-index(v, i), e(v, j, d)],
                    );
                }
            }
        }
    }
    for (i, row) in T.iter().enumerate() {
        for (j, &d) in row.iter().enumerate() {
            a.add(
                format!("wrongLabel failure {i} {j}"),
                &[-index(15, i), -index(16, j), -e(15, 16, d)],
            );
        }
    }
}

fn normal(a: &mut Proof) {
    let e = edge(a.sample.side.len());
    for (i, row) in T[..3].iter().enumerate() {
        for (j, &d) in row.iter().enumerate().skip(3) {
            let k = j - 3;
            if R.contains(&d) {
                let (p, q) = if d == 1 {
                    ("hl", "lh")
                } else {
                    ("back", "forward")
                };
                a.add(format!("unitEq (F.signs.{p} {k})"), &[e(i, j, d)]);
                a.add(format!("unitEq (F.signs.{q} {k})"), &[e(j, i, -d)]);
            } else {
                a.step(format!("have n{i} : ¬ JointRed M p{i} p{j} := fun t ↦ (F.cycle.edges {i} {k}).mp t rfl"));
                a.add(
                    format!("unitEq (PathTests.missing h{j} n{i})"),
                    &[e(i, j, d)],
                );
                a.add(
                    format!("unitEq (PathTests.missing h{i} (fun x ↦ n{i} x.symm))"),
                    &[e(j, i, -d)],
                );
            }
        }
    }
    a.add("unitEq F.start", &[e(6, 0, 1)]);
    for j in 3..6 {
        a.add(format!("unitEq (F.outside {})", j - 3), &[e(6, j, -2)]);
    }
    a.step("have noTable");
    let mut denied = vec![];
    for (i, row) in T.iter().enumerate() {
        for (j, &d) in row.iter().enumerate() {
            a.step(format!("    (x{i}{j} : first M p{i} p{j} = {})", label(d)));
            denied.push(-e(i, j, d));
        }
    }
    a.block(
        "    (a : first M p1 p6 ≠ b) (z : first M p5 p7 ≠ 7 - b) : False := by
  refine failure (.inl ⟨?_,a,z⟩)
  intro i j
  fin_cases i <;> fin_cases j <;> assumption
have noTurn : first M p6 p2 = 3 - d → first M p0 p2 = b → first M p2 p0 = 3 - d → False :=
  fun x y z ↦ failure (.inr ⟨x,y,z⟩)",
    );
    denied.extend([e(1, 6, 2), e(5, 7, -2)]);
    a.add("noTable", &denied);
    a.add("noTurn", &[-e(6, 2, -1), -e(0, 2, 2), -e(2, 0, -1)]);
}

pub(super) fn build(a: &mut Proof, s: &Sample, stage: &str, count: usize) -> String {
    let e = edge(s.side.len());
    let mut out = header(
        &format!("Comparisons to the six vertices, {stage}"),
        "HexagonTableRules",
    )
    .replace("meta import", "import Mathlib.Tactic.FinCases\nmeta import")
    .replace(
        "open Filter Deletion Rules",
        "open Filter Deletion Rules Hexagon.Frame",
    );
    out += &format!(
        "theorem Hexagon.Frame.test{stage} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    (F : Hexagon.Frame M b d) (k : Blue b) (r : Red d)"
    );
    if stage != "Normal" {
        out += " (base : F.Normal)";
    }
    match stage {
        "Normal" => {
            out += " :
    F.Normal ∨ (first M F.P (F.H 2) = 3 - d ∧ first M (F.H 0) (F.H 2) = b ∧
      first M (F.H 2) (F.H 0) = 3 - d) := by
  by_contra failure\n"
        }
        "High" | "Low" => {
            out += &format!(
                "
    (p15 : Ultrafilter X) (h15 : AtEnd M {} p15) :
    ∃ i, p15 ∈ F.cell i := by
  by_contra failure\n",
                label(s.side[15])
            )
        }
        "Outside" => {
            let z = s.side.len() + count;
            out += &format!(
                "
    (x : X) (p15 p16 : Ultrafilter X) (g15 : p15 ∈ F.cell 6) (g16 : p16 ∈ F.cell 7)
    (m15 : Red (first M (pure x) p15)) (m16 : Red (first M (pure x) p16)) : False := by
  let p{z} : Ultrafilter X := pure x
  have h15 : AtEnd M b p15 := g15.1
  have h16 : AtEnd M (7 - b) p16 := g16.1\n"
            );
            for v in [15, 16] {
                for (j, &d) in T[v - 9].iter().enumerate() {
                    a.add(format!("unitEq (g{v}.2 {j})"), &[e(v, j, d)]);
                }
                a.add(
                    format!("rb m{v} {}", blue(s.side[v])),
                    &[-e(z, v, s.side[v])],
                );
            }
        }
        _ => {
            out += &format!(
                "
    (i15 : Fin 8) (i16 : Fin 6) (p15 p16 : Ultrafilter X)
    (g15 : p15 ∈ F.cell i15) (g16 : p16 ∈ F.cell (Fin.castLE (by decide) i16))
    (t15 : side b i15 = {})
    (t16 : side b (Fin.castLE (by decide) i16) = {}) :
    first M p15 p16 = value b d i15 i16 := by
  by_contra failure
  have h15 := g15.1
  have h16 := g16.1
  rw [t15] at h15
  rw [t16] at h16\n",
                label(s.side[15]),
                label(s.side[16])
            );
            pair(a, s);
        }
    }
    for (i, &b) in SIDE.iter().enumerate() {
        a.step(format!("let p{i} := F.point {i}"));
        a.step(format!(
            "have h{i} : AtEnd M {} p{i} := F.endPoint {i}",
            label(b)
        ));
    }
    a.block("let p8 := F.S\nhave s8 := F.pair\nhave a8 := s8.arch k");
    for &(i, j, w, d) in &s.returns[..7] {
        if d != 0 {
            let (fact, eq) = if d == 1 {
                (format!("F.cycle.diagonal {i}"), format!("F.signs.hl {i}"))
            } else {
                (
                    format!("F.cycle.step {}", j - 3),
                    format!("F.signs.back {}", j - 3),
                )
            };
            a.block(&format!(
                "obtain ⟨p{w},s{w}⟩ := ({fact}).separation k h{i} h{j}
have a{w} : Arch M p{i} p{j} p{w} b (first M p{i} p{j}) := s{w}.arch k
have z{w} : first M p{i} p{j} = {} := {eq}
rw [z{w}] at a{w}",
                label(d)
            ));
        }
        a.add(format!("unitEq s{w}.left"), &[e(i, w, 2)]);
        a.add(format!("unitEq s{w}.right"), &[e(j, w, -2)]);
    }
    a.add("rb (F.pair.hits k).1 (br k)", &[-e(6, 7, -2)]);
    a.add("rb (F.pair.hits k).2 k", &[-e(7, 6, 2)]);
    if stage == "Normal" {
        normal(a);
    } else {
        for (i, row) in T.iter().enumerate() {
            for (j, &d) in row.iter().enumerate() {
                a.add(format!("unitEq (base.rows {i} {j})"), &[e(i, j, d)]);
            }
        }
        a.add("base.high", &[-e(1, 6, 2)]);
        a.add("base.low", &[-e(5, 7, -2)]);
    }
    if matches!(stage, "High" | "Low") {
        for (i, row) in T.iter().enumerate() {
            if SIDE[i] != s.side[15] {
                continue;
            }
            a.step(format!("have no{i}"));
            let mut denied = vec![];
            for (j, &d) in row.iter().enumerate() {
                a.step(format!("    (x{j} : first M p15 p{j} = {})", label(d)));
                denied.push(-e(15, j, d));
            }
            a.block(&format!("    : False := by\n  refine failure ⟨{i},h15,?_⟩\n  intro j\n  fin_cases j <;> assumption"));
            a.add(format!("no{i}"), &denied);
        }
    }
    out
}

pub(super) fn cuts(a: &mut Proof, n: usize) {
    let e = edge(n);
    for i in 0..6 {
        let j = i / 3 * 3 + (i + 2) % 3;
        let kind = if i < 3 { "H" } else { "L" };
        for u in 0..a.rows {
            for v in 0..n {
                for d in R {
                    let args = format!("F k r {} p{u} p{v} {}", i % 3, red(d));
                    a.add(
                        format!("cut{kind} {args}"),
                        &[-e(u, i, 1), -e(v, j, -1), -e(u, v, d)],
                    );
                    a.add(
                        format!("cut{kind}R {args}"),
                        &[-e(v, i, 1), -e(u, j, -1), -e(u, v, d)],
                    );
                }
            }
        }
    }
}
