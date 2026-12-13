//! Probe paths with fixed signs, and an ordinary row on the ten-cycle.
use super::*;

pub(super) fn emit(name: &str, key: &str, data: Certificate) -> Result<Modules> {
    let (mut sample, roots, hints) = inputs(name, key, data)?;
    let witnesses = std::mem::take(&mut sample.witnesses);
    sample.extra += witnesses.len();
    let mut a = Proof::new(&sample, roots, hints);
    let (size, kind, file) = match name {
        "certcycle8" => (8, "cycle8", "DirectedCycle8"),
        "directed_path11" => (11, "path11", "DirectedPath11"),
        _ => (10, "tenTypes", "DirectedTenTypes"),
    };
    let cy = size != 11;
    let text = if size == 10 {
        header(
            "Ordinary labels on a directed ten-cycle",
            "DirectedTenRules",
        ) + "theorem DirectedPattern.tenTypes {X : Type*} {M : code.Rep X} {b d : ℕ}
    (sep : JointSeparation M b) (k : Blue b) (r : Red d)
    {p : Fin 10 → Ultrafilter X} (pat : DirectedPattern M b d 10 true p)
    (orient : first M (p 0) (p 8) = d → first M (p 0) (p 2) = 3 - d) :
    PentagonLabels M b d := by
  classical
"
    } else {
        header(&format!("Directed crossing test, {kind}"), "DirectedRules")
            + &format!(
                "theorem DirectedPattern.{kind} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    (sep : JointSeparation M b) (k : Blue b) (r : Red d)
    {{p : Fin {size} → Ultrafilter X}} (pat : DirectedPattern M b d {size} {cy} p) : False := by
"
            )
    };
    let n = sample.side.len();
    let e = edge(n);
    for i in 0..size {
        a.step(format!("let p{i} := p {i}"));
        a.step(format!(
            "have h{i} : AtEnd M {} p{i} := pat.ends {i}",
            label(sample.side[i])
        ));
    }
    let mut facts = sample.facts.clone();
    facts.sort_unstable();
    for (i, j, d) in facts {
        if j < size {
            a.step(format!(
                "have e{i}_{j} : first M p{i} p{j} = {} := pat.labels {i} {j} (by decide)",
                label(d)
            ));
            a.add(format!("unitEq e{i}_{j}"), &[e(i, j, d)]);
        }
    }
    for &(i, j, w, d) in &sample.returns {
        a.step(format!(
            "obtain ⟨p{w},a{w},l{w},u{w}⟩ := DirectedPattern.edge sep k {} h{i} h{j} e{i}_{j}",
            red(d)
        ));
        a.add(format!("unitEq l{w}"), &[e(i, w, 2)]);
        a.add(format!("unitEq u{w}"), &[e(j, w, -2)]);
    }
    if size == 10 {
        pentagon(&mut a, &sample);
    }
    a.make(0);
    for (z, (i, w, s, t)) in (n..).zip(witnesses) {
        let joint = if sample.side[i] == 2 {
            format!("a{w}.hw")
        } else {
            format!("(a{w}.wl.revBlue k)")
        };
        a.witness(z, (i, w, s, t), &joint, blue(sample.side[i]));
    }
    Ok(vec![(file.into(), a.finish(text)?)])
}

fn pentagon(a: &mut Proof, sample: &Sample) {
    let x = a.rows - 1;
    let e = edge(sample.side.len());
    a.block(
        "let H : Fin 5 → Ultrafilter X := ![p0,p2,p4,p6,p8]
let S : Fin 5 → Ultrafilter X := ![p10,p12,p14,p16,p18]
let T : Fin 5 → Ultrafilter X := ![p19,p11,p13,p15,p17]
refine ⟨H,S,T,?_⟩
intro x
by_contra no",
    );
    a.step(format!("let p{x} : Ultrafilter X := pure x"));
    for i in 0..5 {
        let pattern = constraints::pentagon(i);
        let ty = pattern
            .map(|(j, d)| format!("first M p{x} p{j} = {}", label(d)))
            .join(" → ");
        a.step(format!("have deny{i} : {ty} → False :="));
        a.step(format!("  fun a c v u l t ↦ no ⟨{i},a,c,v,u,l,t⟩"));
        a.add(format!("deny{i}"), &pattern.map(|(j, d)| -e(x, j, d)));
    }
    for (j, d) in [(20, 1), (21, 1), (22, -1), (23, -1)] {
        a.step(format!(
            "obtain ⟨p{j},h{j},t{j}⟩ := DirectedPattern.target M x {} {}",
            blue(sample.side[j]),
            red(d)
        ));
        a.add(format!("unitEq t{j}"), &[e(x, j, d)]);
    }
    for (i, &b) in sample.side.iter().enumerate() {
        for (j, &c) in sample.side.iter().enumerate() {
            if b == 2 && c == -2 {
                a.add(
                    format!("DirectedPattern.implies (DirectedPattern.miss sep k h{i} h{j})"),
                    &[-e(i, j, -2), e(j, i, 2)],
                );
                a.add(
                    format!("DirectedPattern.implies (DirectedPattern.backMiss sep k h{i} h{j})"),
                    &[-e(j, i, 2), e(i, j, -2)],
                );
            }
        }
    }
    a.add(
        "DirectedPattern.implies orient",
        &[-e(0, 8, 1), e(0, 2, -1)],
    );
}
