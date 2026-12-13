//! Double misses and the two tests for hidden partners share a retained
//! path. Four of its middle probes have only one known bound.
use super::*;

pub(super) fn build(
    a: &mut Proof,
    sample: &Sample,
    requests: &[(usize, usize, i32, i32)],
    name: &str,
    key: &str,
) -> (String, String) {
    let n = sample.side.len();
    let early = sample.copies[0].3;
    let double = name == "double_miss";
    let e = edge(n);
    for &(i, j, s) in &sample.children[if double { 2 } else { 0 }..] {
        choose(a, sample, i, j, s, double);
    }
    a.start(early);
    guarded_marks(a, sample);
    let (file, text) = if double {
        facts(
            a,
            n,
            &[
                (0, 1, -2, "u0"),
                (1, 0, 2, "u1"),
                (0, 2, -1, "hidden.left"),
                (1, 2, 1, "hidden.right"),
                (0, 3, -2, "u2"),
                (3, 0, 2, "u3"),
            ],
        );
        a.block(
            "obtain ⟨x,y,z,sx,sy,sz,exy,exz,ezy⟩ := v1.path.sample
  ((v1.retain F41).and (v3.retain F41))
  ((v13.retain F41).and (v15.retain F41))
  (((v5.retain F41).and (v7.retain F41)).and ((v9.retain F41).and (v11.retain F41)))",
        );
        (
            "DoubleMissConflict".into(),
            header(
                "Two missed conditional companions",
                "HiddenPartnerRules\npublic import Solution.Theory.RA79.CrossWitness",
            ) + DOUBLE,
        )
    } else {
        facts(
            a,
            n,
            &[
                (0, 1, -2, "hidden.forward"),
                (1, 0, 2, "hidden.backward"),
                (0, 2, -1, "hidden.left"),
                (1, 2, 1, "hidden.right"),
                (0, 5, 2, "left.left"),
                (3, 5, -2, "left.right"),
                (4, 6, 2, "right.left"),
                (1, 6, -2, "right.right"),
            ],
        );
        splits(a, n, &[(0, 3, "left"), (4, 1, "right")]);
        let theorem = if key == "0" {
            a.add(
                "deny",
                &[-e(3, 0, 1), -e(4, 1, -1), -e(3, 2, 2), -e(4, 2, -2)],
            );
            PARTNERS_ZERO
        } else {
            a.add(
                "deny",
                &[
                    -e(0, 3, 1),
                    -e(1, 4, -1),
                    -e(2, 0, 1),
                    -e(2, 1, -1),
                    -e(1, 5, -1),
                    -e(0, 6, 1),
                ],
            );
            second_test(a, sample);
            PARTNERS_ONE
        };
        a.block(
            "obtain ⟨x,y,z,sx,sy,sz,exy,exz,ezy⟩ := hidden.path.sample
  ((v15.retain F47).and (v17.retain F47))
  ((v19.retain F47).and (v21.retain F47))
  (((v7.retain F47).and (v9.retain F47)).and ((v11.retain F47).and (v13.retain F47)))",
        );
        (
            format!("HiddenPartners{key}"),
            header(
                &format!("Hidden partners, test {key}"),
                "HiddenPartnerRules",
            ) + theorem
                + PARTNERS,
        )
    };

    path(a, n, [1, 2, 2]);
    let samples = if double {
        [
            "sx.1", "sx.2", "sz.1.1", "sz.1.2", "sz.2.1", "sz.2.2", "sy.1", "sy.2",
        ]
    } else {
        [
            "sz.1.1", "sz.1.2", "sz.2.1", "sz.2.2", "sx.1", "sx.2", "sy.1", "sy.2",
        ]
    };
    for (&(i, j, s, u, v), pr) in sample.copies.iter().zip(samples) {
        a.step(format!("obtain ⟨p{u},p{v},t{u}⟩ := {pr}"));
        a.copy(n + i, Some(i), j, u, early, s);
        let high = sample.side[u] == 2;
        let window = if high { "backWindow" } else { "window" };
        a.step(format!(
            "have f{u} := h{u}.escapes {}",
            blue(sample.side[u])
        ));
        a.step(format!("have w{v} := t{u}.{window} k"));
        if high {
            a.joint(v, u, -2, &format!("t{u}.side"));
        }
        a.marks(v);
    }
    for (z, &(i, j, s, t)) in (n + 3..).zip(requests) {
        let (leg, k) = if j < n && i == if double { n } else { n + 2 } {
            (
                format!("(orderedJoint t{}.mark)", j - 1),
                if double {
                    "k"
                } else {
                    blue(-sample.side[j - 1])
                },
            )
        } else if let Some(leg) = a.legs.get(&(i, j)) {
            (leg.clone(), "k")
        } else {
            (format!("({}.revBlue k)", a.legs[&(j, i)]), "(br k)")
        };
        a.witness(z, (i, j, s, t), &leg, k);
        if !double && matches!((s, t), (1, -2) | (2, -1)) {
            let rule = if s == 1 {
                "redBlueWitness"
            } else {
                "blueRedWitness"
            };
            *a.steps.last_mut().unwrap() =
                format!("obtain ⟨p{z},q{z}⟩ := HiddenRules.{rule} {leg} k r");
        }
    }
    (file, text)
}

fn choose(a: &mut Proof, sample: &Sample, i: usize, j: usize, s: i32, double: bool) {
    let w = j + 1;
    let b = sample.side[j];
    let k = blue(-b);
    let r = red(s);
    if double && j > 15 {
        a.step(format!(
            "obtain ⟨p{j},p{w},c{j}⟩ := mixed (M := M) p{i} {k} {r}"
        ));
    } else {
        a.step(format!(
            "obtain ⟨p{j},p{w},v{j}⟩ := conditional (M := M) p{i} {k} {r}"
        ));
        a.step(format!("have c{j} := v{j}.mixed"));
    }
    if i != 2 {
        if b == -2 {
            a.step(format!("have a{w} := c{j}.arch h{i}"));
            a.step(format!("have h{j} := c{j}.lo"));
        } else {
            a.step(format!("have a{w} := c{j}.backArch k {r} h{i}"));
            a.step(format!("have h{j} := a{w}.hi"));
        }
        return;
    }
    a.step(format!("have risk{w} := c{j}.risk {k}"));
    a.step(format!("have f{w} := risk{w}.free"));
    a.step(format!("have h{j} := c{j}.lo"));
    if b == -2 {
        a.joint(i, w, 2, &format!("c{j}.hw"));
        a.joint(w, j, 2, &format!("c{j}.wl"));
    } else {
        a.step(format!("have rl{j} := c{j}.wl.revBlue (br k)"));
        a.step(format!("have rh{j} := c{j}.hw.revBlue (br k)"));
        a.step(format!("rw [bd k] at h{j} rl{j} rh{j} risk{w}"));
        a.step(format!("have rr{j} := c{j}.hl.revRed {r}"));
        if s == -1 {
            a.step(format!("rw [rd r] at rr{j}"));
        }
        a.joint(j, i, -s, &format!("rr{j}"));
        a.joint(j, w, 2, &format!("rl{j}"));
        a.joint(w, i, 2, &format!("rh{j}"));
    }
}

// At an uncertain window only tests in the same direction need a guard.
fn guarded_marks(a: &mut Proof, sample: &Sample) {
    let n = sample.side.len();
    let rows = a.rows;
    let e = edge(n);
    let far = |w: usize| (1 + 4 * n * rows + w) as i32;
    let direction = |d| if d == 2 { "Up" } else { "Down" };
    for &(p, c, _) in &sample.children {
        if p != 2 {
            continue;
        }
        let w = c + 1;
        let risk = sample.side[c];
        for i in 0..rows {
            a.add(
                format!("HiddenRules.far{} k M p{i} p{w}", direction(risk)),
                &[-far(w), -e(i, w, -risk)],
            );
            for (j, &b) in sample.side.iter().enumerate() {
                if b == 0 {
                    continue;
                }
                let rule = if risk == b { "same" } else { "other" };
                for s in R {
                    let clause = [-e(i, w, s), -e(i, j, s), e(j, w, -b), far(w)];
                    a.add(
                        format!(
                            "HiddenRules.{rule}{} k {} p{i} risk{w} h{j}",
                            direction(b),
                            red(s)
                        ),
                        &clause[..if risk == b { 4 } else { 3 }],
                    );
                }
            }
            for v in sample
                .returns
                .iter()
                .map(|r| r.2)
                .chain(sample.copies.iter().map(|c| c.4))
            {
                for s in R {
                    let clause = [-e(i, v, s), -e(i, w, s), e(w, v, -risk), -far(w)];
                    if !a.wanted.contains(clause.as_slice()) {
                        continue;
                    }
                    let term = if risk == -2 {
                        format!("HiddenRules.targetDown k {} p{i} p{w} w{v}", red(s))
                    } else {
                        format!(
                            "fun x y n (q : AtEnd M b p{w}) ↦ Rules.markUp k {} p{i} w{v} q x y n",
                            red(s)
                        )
                    };
                    a.add(term, &clause);
                }
            }
        }
    }
}

fn second_test(a: &mut Proof, sample: &Sample) {
    let side = &sample.side;
    let e = edge(side.len());
    a.block(
        "have path20 := v19.path.reverseMixed (br k) r
rw [bd k] at path20",
    );
    for (i, j, w, d) in [(0, 1, 2, 1), (1, 0, 2, -1), (1, 19, 20, 1)] {
        let args = if w == 2 {
            "r h0 h1 hidden.path"
        } else {
            "(rr r) h19 h1 path20"
        };
        let rule = if i == 0 { "high" } else { "low" };
        for (p, &b) in side.iter().enumerate() {
            if b != side[j] {
                continue;
            }
            let mut clause = [
                -e(i, j, b),
                -e(j, i, side[i]),
                e(i, p, b),
                e(p, i, side[i]),
                e(p, i, d),
            ];
            let mut t = format!("HiddenRules.{rule} tests sep prev k {args} h{p}");
            if w == 20 {
                if a.wanted.contains(clause.as_slice()) {
                    a.step(format!("have prior20 := {t}"));
                    a.step("rw [rd r] at prior20");
                }
                t = "prior20".into();
            }
            a.add(format!("HiddenRules.firstOf ({t})"), &clause);
            clause[4] = e(p, w, side[i]);
            a.add(format!("HiddenRules.secondOf ({t})"), &clause);
        }
    }
    for &(i, j, s) in &sample.children {
        if side[i] == 0 {
            continue;
        }
        let &(_, l, _) = sample
            .children
            .iter()
            .find(|&&(p, _, t)| p == i && t == -s)
            .unwrap();
        let clause = [-e(i, j, side[j]), e(i, l, -s)];
        if !a.wanted.contains(clause.as_slice()) {
            continue;
        }
        let k = blue(side[i]);
        if s == -1 {
            a.step(format!(
                "have op{j} := opposite {k} (rr r) h{i} v{j} (N := p{l}) (V := p{})",
                l + 1
            ));
            a.step(format!("rw [rd r] at op{j}"));
            a.step(format!("have sign{j} := op{j} v{l}"));
        } else {
            a.step(format!("have sign{j} := opposite {k} r h{i} v{j} v{l}"));
        }
        if side[i] == -2 {
            a.step(format!("rw [bd k] at sign{j}"));
        }
        a.add(format!("HiddenRules.implies sign{j}"), &clause);
    }
}
