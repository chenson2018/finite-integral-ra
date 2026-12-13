//! Lean reconstructions for crossing graphs and their components.
use super::*;
use constraints::paths;

mod islands;
mod lengths;
mod trees;

pub(super) fn emit(name: &str, key: &str, data: Certificate) -> Result<Modules> {
    let (sample, roots, hints) = inputs(name, key, data)?;
    let mut a = Proof::new(&sample, roots, hints);
    // Witness colours depend on their positions in the crossing graph.
    // Choose them explicitly after the endpoint hypotheses are available.
    if name != "local" {
        a.sample.extra += a.sample.witnesses.len();
        a.sample.witnesses.clear();
    }
    let (file, text) = match name {
        "local" => ("PathLocal".into(), local(&mut a)),
        "paths" | "nosquare" => pattern(&mut a, &sample, key)?,
        "lengths" => (
            format!("ParallelLengths{key}"),
            lengths::build(&mut a, &sample, key.parse()?)?,
        ),
        "islands" => (
            format!("Island{key}"),
            islands::build(&mut a, &sample, key)?,
        ),
        "two_trees" => (
            format!("TwoTrees{key}"),
            trees::build(&mut a, &sample, key)?,
        ),
        _ => anyhow::bail!("unknown graph family {name}"),
    };
    Ok(vec![(file, a.finish(text)?)])
}

fn local(a: &mut Proof) -> String {
    let text = header(
        "A return on a pair with two joint signs",
        "CheckedReciprocity",
    ) + "theorem BlueSides.localConflict {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p2 : Ultrafilter X} (k : Blue b) (r : Red d) (u : BlueSides M p0 p1 p2 b)
    (hl : first M p0 p1 = d) (lh : first M p1 p0 = 3 - d)
    (hw : first M p0 p2 = 3 - d) (lw : first M p1 p2 = 7 - b)
    (j : Joint M p0 p1 (3 - d)) : False := by
  classical
  have h0 := u.hi
  have h1 := u.lo
  have a2 : Arch M p0 p1 p2 b d := ⟨h0,h1,orderedJoint hl,u.hw,u.wl⟩
  obtain ⟨p3,p4,v3⟩ := conditional (M := M) p0 k (rr r)
  have c3 := v3.mixed
  have h3 := c3.lo
  have a4 := c3.arch h0
";
    a.make(1);
    a.steps.retain(|t| t != "have f11 := h11.escapes (br k)");
    a.prefix(11);
    a.block(
        "have g := genericRow M p1 F11
have hx := v3.retain F11
have jj := j
obtain ⟨D,l0,l1,c⟩ := jj
rw [← l0] at hx
rw [← l1] at g
obtain ⟨⟨x,y⟩,⟨p11,_,t11⟩,ty,xy⟩ := ((pull hx).and ((pull g).and c)).exists
rw [l0] at t11
rw [l1] at ty
let p16 : Ultrafilter X := pure x
let p17 : Ultrafilter X := pure y
have h11 := t11.target
have f11 := h11.escapes (br k)
have jxy := orderedJoint ((firstPurePure M x y).trans xy)",
    );
    a.inherit(11, 3, 11, "t11.oldU");
    a.inherit(16, 0, 11, "t11.oldP");
    a.inherit(17, 1, 11, "ty");
    a.joint(0, 1, -1, "j");
    a.joint(16, 17, -1, "jxy");
    let e = edge(a.sample.side.len());
    for (i, j, d, value) in [
        (0, 1, 1, "hl"),
        (1, 0, -1, "lh"),
        (0, 2, -1, "hw"),
        (1, 2, -2, "lw"),
        (16, 11, -1, "t11.sign"),
    ] {
        a.add(format!("unitEq {value}"), &[e(i, j, d)]);
    }
    text
}

pub(super) fn graph_clauses(a: &mut Proof, full: bool) {
    let side = a.sample.side.clone();
    let e = edge(side.len());
    for (i, &s) in side.iter().enumerate() {
        if s != 2 {
            continue;
        }
        for (j, &t) in side.iter().enumerate() {
            if t == -2 {
                a.add(
                    format!("HiddenRules.implies (missReverse k h{i} h{j})"),
                    &[-e(i, j, -2), e(j, i, 2)],
                );
                a.add(
                    format!("HiddenRules.implies (missReverseBack k h{i} h{j})"),
                    &[-e(j, i, 2), e(i, j, -2)],
                );
            }
        }
    }
    for (i, j, d) in a.sample.children.clone() {
        let args = format!("{} {} h{i}", blue(side[i]), red(d));
        a.step(format!("have hit{j} := c{j}.hitAtEnd {args}"));
        if full {
            a.step(format!("have mm{j} := c{j}.mismatchMarks {args}"));
        }
        if side[i] == -2 {
            let mm = if full {
                format!(" mm{j}")
            } else {
                String::new()
            };
            a.step(format!("rw [bd k] at hit{j}{mm}"));
        }
        a.add(format!("hit{j}"), &[-e(i, j, side[j])]);
        if full {
            if d == -1 {
                a.step(format!("rw [rd r] at mm{j}"));
            }
            for (x, proj) in [(i, 1), (j, 2)] {
                a.add(
                    format!("PathTests.part{proj} mm{j}"),
                    &[-e(i, j, -d), e(x, j + 1, side[x])],
                );
            }
        }
    }
}

fn separation(a: &mut Proof, h: usize, l: usize, w: usize, source: String) {
    let e = edge(a.sample.side.len());
    a.step(format!(
        "obtain ⟨p{w},s{w}⟩ := {source}.separation k h{h} h{l}"
    ));
    a.step(format!("have a{w} := s{w}.arch k"));
    a.add(format!("unitEq s{w}.left"), &[e(h, w, 2)]);
    a.add(format!("unitEq s{w}.right"), &[e(l, w, -2)]);
}

fn graph_witnesses(a: &mut Proof, s: &Sample, n: usize) {
    for (idx, &(i, j, u, v)) in s.witnesses.iter().enumerate() {
        let colour = if i < n && j < n { blue(s.side[j]) } else { "k" };
        a.witness(
            s.side.len() + idx,
            (i, j, u, v),
            &a.legs[&(i, j)].clone(),
            colour,
        );
    }
    graph_clauses(a, true);
}

fn pattern(a: &mut Proof, s: &Sample, case: &str) -> Result<(String, String)> {
    let e = edge(s.side.len());
    let n = s.returns[0].2;
    let name = match case {
        "7" => "seven",
        "8" => "eight",
        "9" => "nine",
        _ => case,
    };
    let matrix = paths::matrix(case);
    let title = if matrix.is_some() {
        format!("The {name} incidence obstruction")
    } else {
        format!("The {case}-vertex crossing test")
    };
    let mut text = header(&title, "PathRules");
    let vars = if matrix.is_some() { "b" } else { "b d" };
    let probes = (0..n)
        .map(|i| format!("p{i}"))
        .collect::<Vec<_>>()
        .join(" ");
    let sign = if matrix.is_some() { "" } else { " (r : Red d)" };
    writeln!(text,"theorem PathTests.{name} {{X : Type*}} {{M : code.Rep X}} {{{vars} : ℕ}}\n    {{{probes} : Ultrafilter X}} (k : Blue b){sign}")?;
    for i in 0..n {
        writeln!(text, "    (h{i} : AtEnd M {} p{i})", label(s.side[i]))?;
    }
    if let Some(m) = matrix {
        let j = m.len();
        a.step(format!("let d := first M p0 p{j}"));
        a.step(format!("have r : Red d := e0{j}.redFirst k h0 h{j}"));
        a.add(format!("unitEq (Eq.refl (first M p0 p{j}))"), &[e(0, j, 1)]);
    }
    for i in 0..n {
        for j in i + 1..n {
            if s.side[i] == s.side[j] {
                continue;
            }
            let (h, l) = if s.side[i] == 2 { (i, j) } else { (j, i) };
            if let Some(&(_, _, w, _)) = s
                .returns
                .iter()
                .find(|&&(x, y, _, d)| x == h && y == l && d == 0)
            {
                writeln!(text, "    (e{i}{j} : JointRed M p{i} p{j})")?;
                let rev = if h == j { ".symm" } else { "" };
                separation(a, h, l, w, format!("e{i}{j}{rev}"));
            } else if s.facts.contains(&(i, j, s.side[j])) {
                writeln!(text, "    (n{i}{j} : ¬ JointRed M p{i} p{j})")?;
                a.step(format!("have b{i}{j} := PathTests.missing h{j} n{i}{j}"));
                a.step(format!("have m{i}{j} := orderedJoint b{i}{j}"));
                a.add(format!("unitEq b{i}{j}"), &[e(i, j, s.side[j])]);
                a.legs.insert((i, j), format!("m{i}{j}"));
            }
        }
    }
    if matrix.is_none() {
        for &(i, j, d) in &s.facts {
            if d.abs() == 1 {
                writeln!(
                    text,
                    "    (sign{i}{j} : first M p{i} p{j} = {})",
                    if d == 1 { "d" } else { "3 - d" }
                )?;
                a.add(format!("unitEq sign{i}{j}"), &[e(i, j, d)]);
            }
        }
    }
    for &(i, q) in paths::inclusions(case) {
        writeln!(
            text,
            "    (i{i}{q} : neighbours M b p{i} ⊆ neighbours M b p{q})"
        )?;
        for (j, &t) in s.side.iter().enumerate() {
            if t == -2 {
                a.add(
                    format!("PathTests.included k h{q} h{j} i{i}{q}"),
                    &[e(i, j, -2), -e(q, j, -2)],
                );
            }
        }
    }
    if case == "leaf" {
        text += "    (no : ¬ JointRed M p0 p3)\n";
        a.add("unitEq (PathTests.missing h3 no)", &[e(0, 3, 2)]);
        a.add(
            "unitEq (PathTests.missing h0 (fun w ↦ no w.symm))",
            &[e(3, 0, 2)],
        );
    }
    if case == "spider" {
        for (i, q) in [(1, 2), (1, 3), (2, 3)] {
            writeln!(
                text,
                "    (i{i}{q} : neighbours M b p{i} ∩ neighbours M b p{q} ⊆ neighbours M b p0)"
            )?;
            for (j, &t) in s.side.iter().enumerate() {
                if t == -2 {
                    a.add(
                        format!("PathTests.fan k h0 h{i} h{q} h{j} i{i}{q}"),
                        &[-e(j, 0, 2), e(j, i, 2), e(j, q, 2)],
                    );
                }
            }
        }
    }
    text.pop();
    text += " : False := by\n";
    a.make(0);
    graph_witnesses(a, s, n);
    Ok((
        format!("Path{}{}", name[..1].to_uppercase(), &name[1..]),
        text,
    ))
}
