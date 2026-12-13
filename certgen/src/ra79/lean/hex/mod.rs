//! Resolve the ordered six-cycle, its ordinary points, and projected rows.
use super::graph::graph_clauses;
use super::*;
use constraints::{SIDE, TABLES};
mod projection;
mod table;
const T: [[i32; 6]; 8] = TABLES[0];
fn end(b: i32) -> &'static str {
    if b == 2 {
        "High"
    } else {
        "Low"
    }
}

pub(super) fn emit(name: &str, key: &str, data: Certificate) -> Result<Modules> {
    let (mut sample, roots, hints) = inputs(name, key, data)?;
    let witnesses = std::mem::take(&mut sample.witnesses);
    sample.extra += witnesses.len();
    let mut a = Proof::new(&sample, roots, hints);
    let (module, text) = match name {
        "hexagon" => ("HexagonOrdered".into(), oriented(&mut a, &sample)),
        "hexextra" => (
            format!("HexagonExternal{key}"),
            external(&mut a, &sample, key.parse()?, witnesses.len()),
        ),
        "nohex" => (
            format!("HexagonPoint{key}"),
            point(&mut a, &sample, key.parse()?, witnesses.len()),
        ),
        "hex_table" => (
            format!("HexagonTable{key}"),
            table::build(&mut a, &sample, key, witnesses.len()),
        ),
        _ => anyhow::bail!("unknown hexagon test {name}"),
    };
    a.make(0);
    if name == "hex_table" {
        graph_clauses(&mut a, true);
    }
    for (k, (i, w, u, v)) in witnesses.into_iter().enumerate() {
        let joint = if sample.side[i] == 2 {
            format!("a{w}.hw")
        } else {
            format!("(a{w}.wl.revBlue k)")
        };
        a.witness(
            k + sample.side.len(),
            (i, w, u, v),
            &joint,
            blue(sample.side[i]),
        );
    }
    if name == "hex_table" {
        table::cuts(&mut a, sample.side.len());
    } else {
        graph_clauses(&mut a, false);
    }
    let mut modules = vec![(module, a.finish(text)?)];
    if name == "hexagon" {
        let rows = projection::rows()?;
        modules.push(("HexagonAllowed".into(), projection::certify(&rows)?));
        modules.push(("HexagonDeletion".into(), projection::elimination(&rows)?));
    }
    Ok(modules)
}

fn start(a: &mut Proof) {
    for i in 0..3 {
        let j = i + 3;
        a.block(&format!(
            "let p{i} := H {i}\nlet p{j} := L {i}\nhave h{i} := c.high {i}\nhave h{j} := c.low {i}"
        ));
    }
}
fn missing(a: &mut Proof, i: usize) {
    let j = 3 + (i + 1) % 3;
    let e = edge(a.sample.side.len());
    a.step(format!(
        "have n{i}{j} : ¬ JointRed M p{i} p{j} := fun a ↦ (c.edges {i} {}).mp a rfl",
        j - 3
    ));
    a.add(
        format!("unitEq (PathTests.missing h{j} n{i}{j})"),
        &[e(i, j, -2)],
    );
}
fn separation(a: &mut Proof, i: usize, j: usize, w: usize, fact: &str) {
    let e = edge(a.sample.side.len());
    a.step(format!(
        "obtain ⟨p{w},s{w}⟩ := {fact}.separation k h{i} h{j}"
    ));
    a.step(format!("have a{w} := s{w}.arch k"));
    a.add(format!("unitEq s{w}.left"), &[e(i, w, 2)]);
    a.add(format!("unitEq s{w}.right"), &[e(j, w, -2)]);
}

fn oriented(a: &mut Proof, s: &Sample) -> String {
    let mut out = header("The ordered signs around a six-cycle", "HexagonBase")
        .replace("meta import", "import Mathlib.Tactic.FinCases\nmeta import");
    out += "theorem Hexagon.oriented {X : Type*} {M : code.Rep X} {b d : ℕ}
    {H L : Fin 3 → Ultrafilter X} (c : Hexagon M b H L) (k : Blue b) (r : Red d)
    (seed : first M (H 0) (L 0) = d) : Signs M H L d := by
  by_contra denial\n";
    let e = edge(s.side.len());
    a.add("unitEq seed", &[e(0, 3, 1)]);
    start(a);
    let mut directed = vec![];
    for i in 0..3 {
        missing(a, i);
        for (j, d) in [(3 + i, 1), (3 + (i + 2) % 3, -1)] {
            let term = if d == 1 {
                format!("c.diagonal {i}")
            } else {
                format!("c.step {}", j - 3)
            };
            a.step(format!("have e{i}{j} : JointRed M p{i} p{j} := {term}"));
            a.add(
                format!("rb (e{i}{j}.redFirst k h{i} h{j}) (br k)"),
                &[-e(i, j, -2)],
            );
            directed.extend([(i, j, d), (j, i, -d)]);
        }
    }
    a.step("have excluded");
    let mut row = vec![];
    for (i, j, d) in directed {
        a.step(format!(
            "    (g{i}{j} : first M p{i} p{j} = {})",
            if d == 1 { "d" } else { "3 - d" }
        ));
        row.push(-e(i, j, d));
    }
    a.block("    : False := by\n  apply denial\n  constructor <;> intro i <;> fin_cases i <;> assumption");
    a.add("excluded", &row);
    for &(i, j, w, d) in &s.returns {
        if d == 0 {
            separation(a, i, j, w, &format!("e{i}{j}"));
        }
    }
    out
}

fn ring(a: &mut Proof, s: &Sample) {
    let e = edge(s.side.len());
    start(a);
    for i in 0..3 {
        missing(a, i);
    }
    for &(i, j, w, _) in &s.returns[..6] {
        let k = j - 3;
        let (m, n, d, fact) = if i == k {
            ("hl", "lh", 1, format!("(c.diagonal {i})"))
        } else {
            ("back", "forward", -1, format!("(c.step {k})"))
        };
        a.add(format!("unitEq (sg.{m} {k})"), &[e(i, j, d)]);
        a.add(format!("unitEq (sg.{n} {k})"), &[e(j, i, -d)]);
        separation(a, i, j, w, &fact);
    }
}

// The target and middle point occupy successive probe columns.
fn fixed(a: &mut Proof, x: usize, i: usize, d: i32) {
    let e = edge(a.sample.side.len());
    let b = -a.sample.side[i];
    let w = i + 1;
    a.step(format!(
        "obtain ⟨p{i},p{w},_,_,t{i}⟩ := Hexagon.target M x{x} {} {}",
        blue(b),
        red(d)
    ));
    if b == 2 {
        a.block(&format!(
            "have h{i} := t{i}.target\nhave w{w} := t{i}.window k"
        ));
    } else {
        a.block(&format!(
            "have h{i} := t{i}.backTarget k\nhave w{w} := t{i}.backWindow k"
        ));
    }
    a.step(format!("have f{w} := t{i}.free"));
    a.add(format!("unitEq t{i}.sign"), &[e(x, i, d)]);
    a.add(format!("unitEq t{i}.mark"), &[e(x, w, b)]);
    a.joint(w, i, b, &format!("t{i}.side"));
    a.marks(w);
}
fn pure(a: &mut Proof, x: usize, v: char) {
    a.block(&format!(
        "let x{x} := {v}\nlet p{x} : Ultrafilter X := pure {v}"
    ));
}
fn joint(a: &mut Proof, x: usize, d: i32) {
    a.step("have jxy := orderedJoint ((firstPurePure M x y).trans xy)");
    a.joint(x, x + 1, d, "jxy");
}
fn point(a: &mut Proof, s: &Sample, stage: usize, count: usize) -> String {
    let title = [
        "Every ordinary point hits the six-cycle",
        "Incompatible hits at different ends",
        "Equal high colours exclude a positive edge",
        "Equal high colours exclude a negative edge",
    ][stage];
    let mut out = header(title, "HexagonPoint");
    out += &format!(
        "theorem Hexagon.point{stage} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{H L : Fin 3 → Ultrafilter X}} (c : Hexagon M b H L) (k : Blue b)
    (r : Red d) (sg : Signs M H L d)"
    );
    let e = edge(s.side.len());
    let x = s.side.len() + count;
    let y = x + 1;
    let points = match stage {
        0 => {
            out += " (x : X)
    (h : ∀ i, first M (pure x) (H i) = b)
    (l : ∀ i, first M (pure x) (L i) = 7 - b) : False := by\n";
            for i in 0..3 {
                a.add(format!("unitEq (h {i})"), &[e(x, i, 2)]);
                a.add(format!("unitEq (l {i})"), &[e(x, i + 3, -2)]);
            }
            vec![(x, 1), (x, -1), (x, 1), (x, -1)]
        }
        1 => {
            out += " {x : X}
    (h : first M (pure x) (H 0) = d) (l : first M (pure x) (L 1) = 3 - d) : False := by\n";
            a.add("unitEq h", &[e(x, 0, 1)]);
            a.add("unitEq l", &[e(x, 4, -1)]);
            vec![(x, -1), (x, 1)]
        }
        _ => {
            let sign = if stage == 2 { "d" } else { "3 - d" };
            out += &format!(
                " {{x y : X}}
    (h : first M (pure x) (H 0) = d) (l : first M (pure y) (H 2) = 3 - d)
    (xy : M.L x y = {sign}) : False := by\n"
            );
            a.add("unitEq h", &[e(x, 0, 1)]);
            a.add("unitEq l", &[e(y, 2, -1)]);
            joint(a, x, R[stage - 2]);
            vec![(x, -1), (x, 1), (x, -1), (y, 1), (y, 1), (y, -1)]
        }
    };
    pure(a, x, 'x');
    if stage >= 2 {
        pure(a, y, 'y');
    }
    ring(a, s);
    for (n, (p, d)) in points.into_iter().enumerate() {
        fixed(a, p, 12 + 2 * n, d);
    }
    out
}

fn external(a: &mut Proof, s: &Sample, stage: usize, count: usize) -> String {
    let mut out = header(
        &format!("An external probe at a monochromatic edge, test {stage}"),
        "HexagonExternalBase",
    );
    let index = stage / 2;
    let low = if index == 0 { "3 - d" } else { "d" };
    let sign = if stage.is_multiple_of(2) {
        "d"
    } else {
        "3 - d"
    };
    out += &format!(
        "theorem Hexagon.external{stage} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{H L : Fin 3 → Ultrafilter X}} (c : Hexagon M b H L) (k : Blue b)
    (r : Red d) (sg : Signs M H L d) {{x y : X}}
    (xl : ∀ i, first M (pure x) (L i) = 7 - b)
    (yh : ∀ i, first M (pure y) (H i) = b)
    (u : first M (pure x) (H 0) = d) (v : first M (pure y) (L {index}) = {low})
    (xy : M.L x y = {sign}) : Outside M b H L := by
  by_contra none\n"
    );
    let e = edge(s.side.len());
    let x = s.side.len() + count;
    let y = x + 1;
    for i in 0..3 {
        a.add(format!("unitEq (xl {i})"), &[e(x, i + 3, -2)]);
        a.add(format!("unitEq (yh {i})"), &[e(y, i, 2)]);
    }
    a.add("unitEq u", &[e(x, 0, 1)]);
    a.add("unitEq v", &[e(y, index + 3, -R[index])]);
    pure(a, x, 'x');
    pure(a, y, 'y');
    joint(a, x, R[stage % 2]);
    ring(a, s);
    for &(i, j, w, _) in &s.returns {
        a.add(format!("rb (s{w}.hits k).1 (br k)"), &[-e(i, j, -2)]);
    }
    for p in 0..2 {
        for (n, d) in R.into_iter().enumerate() {
            let j = 12 + 4 * p + 2 * n;
            fixed(a, x + p, j, d);
            let row: Vec<_> = (0..6)
                .filter(|&i| s.side[i] == -s.side[j])
                .map(|i| -e(j, i, s.side[i]))
                .collect();
            a.add(format!("Hexagon.forbid{} none h{j}", end(s.side[j])), &row);
        }
    }
    out
}
