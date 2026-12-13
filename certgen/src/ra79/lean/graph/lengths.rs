use super::*;

pub(super) fn build(a: &mut Proof, s: &Sample, n: usize) -> Result<String> {
    let e = edge(s.side.len());
    let mut text = header(
        &format!("A path on {n} vertices from a leaf"),
        "PathLifting\npublic import Solution.Theory.RA79.ParallelLengthsRules",
    );
    let last = match n {
        9 => " (g : Leaf M b (p 8))",
        10 => " (g : Leaf M (7 - b) (p 9))",
        _ => "",
    };
    writeln!(
        text,
        "theorem ProbePath.fail{n} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{p : ℕ → Ultrafilter X}} (a : ProbePath M b {n} p) (k : Blue b) (r : Red d)
    (f : Leaf M b (p 0)){last}
    (sign12 : first M (p 1) (p 2) = d) (sign21 : first M (p 2) (p 1) = 3 - d)
    (sign23 : first M (p 2) (p 3) = d) (sign32 : first M (p 3) (p 2) = 3 - d) : False := by"
    )?;
    if n == 10 {
        text += "  classical\n";
    }
    for i in 0..n {
        let end = if i % 2 == 0 { "high" } else { "low" };
        a.step(format!("let p{i} := p {i}"));
        a.step(format!("have h{i} := a.{end} {i} (by decide) (by decide)"));
    }
    for &(h, l, w, _) in &s.returns[..n - 1] {
        let k = h.min(l);
        a.step(format!("have e{k} := a.edge {k} (by decide)"));
        separation(
            a,
            h,
            l,
            w,
            format!("e{k}{}", if h < l { "" } else { ".symm" }),
        );
    }
    for &(i, j, d) in &s.facts {
        if j >= n {
            continue;
        }
        if R.contains(&d) {
            a.add(format!("unitEq sign{i}{j}"), &[e(i, j, d)]);
        } else {
            a.step(format!("have b{i}_{j} := PathTests.missing h{j} (a.miss {i} {j} (by decide) (by decide) (by decide))"));
            a.step(format!("have m{i}_{j} := orderedJoint b{i}_{j}"));
            a.legs.insert((i, j), format!("m{i}_{j}"));
            a.add(format!("unitEq b{i}_{j}"), &[e(i, j, d)]);
        }
    }
    a.make(0);
    if n == 10 {
        middle(a, s)?;
    }
    graph_witnesses(a, s, n);
    leaf(a, s, 0, 1, 2, "f");
    if n != 11 {
        leaf(a, s, n - 1, n - 2, n - 3, "g");
    }
    Ok(text)
}

// In the ten-vertex case only the first 59 probes precede the two
// generic samples. Their eight new targets precede the last four choices.
fn middle(a: &mut Proof, s: &Sample) -> Result<()> {
    let base = 59;
    let e = edge(s.side.len());
    let u = s.side.len() + s.witnesses.len();
    let v = u + 1;
    let before = a
        .steps
        .iter()
        .position(|step| step.starts_with("obtain ⟨p67,"))
        .context("missing final conditional choices")?;
    let later = a.steps.split_off(before);
    a.prefix(base);
    a.step("obtain ⟨u,v,t⟩ := LengthRules.parallel M k r (h4.escapes k) F59");
    a.step(format!("let p{u} : Ultrafilter X := pure u"));
    a.step(format!("let p{v} : Ultrafilter X := pure v"));
    for i in base..base + 8 {
        let d = R[(i - base) % 2];
        let (x, p) = if i < base + 4 { ("u", u) } else { ("v", v) };
        a.step(format!(
            "obtain ⟨p{i},h{i},q{i}⟩ := DirectedPattern.target M {x} {} {}",
            blue(s.side[i]),
            red(d)
        ));
        a.add(format!("unitEq q{i}"), &[e(p, i, d)]);
    }
    a.steps.extend(later);
    for (row, d, leg) in [
        (u, -1, "firstRed"),
        (u, -2, "firstBlue"),
        (v, 1, "lastRed"),
        (v, 2, "lastBlue"),
    ] {
        for i in 0..base {
            for (r, b, c) in BAD {
                if r == d {
                    a.add(
                        format!("Rules.left {} (t.{leg} p{i} m59_{i})", forbidden(r, b, c)),
                        &[-e(row, i, b), -e(4, i, c)],
                    );
                }
            }
        }
    }
    let chord = e(v + 1, 0, 1);
    for i in 0..s.side.len() {
        for (d, b, c) in BAD {
            let rule = forbidden(d, b, c);
            if d == 2 {
                a.add(
                    format!(
                        "LengthRules.fromPositive (M := M) (U := p{u}) (V := p{v}) p{i} {rule}"
                    ),
                    &[-chord, -e(v, i, b), -e(u, i, c)],
                );
            } else if d == -1 {
                a.add(
                    format!("LengthRules.fromNegative p{i} {rule} t.chord"),
                    &[chord, -e(v, i, b), -e(u, i, c)],
                );
            }
        }
    }
    Ok(())
}

fn leaf(a: &mut Proof, s: &Sample, x: usize, y: usize, z: usize, name: &str) {
    let e = edge(s.side.len());
    let b = s.side[x];
    let k = blue(b);
    let source = |i, j| {
        if i < j {
            format!("e{i}")
        } else {
            format!("e{j}.symm")
        }
    };
    let near = source(x, y);
    let next = source(y, z);
    let lo = if b == 2 {
        format!("h{y}")
    } else {
        a.step(format!(
            "have back : AtEnd M (7 - (7 - b)) p{y} := by rwa [bd k]"
        ));
        "back".to_owned()
    };
    a.step(format!(
        "have same{x} := {name}.sameSide {k} h{x} {lo} h{z} {near} {next}"
    ));
    a.add(format!("unitEq same{x}.1"), &[e(x, z, b)]);
    a.add(format!("unitEq same{x}.2"), &[e(z, x, b)]);
    for &(i, j, d) in &s.children {
        if i != x {
            continue;
        }
        for (p, &side) in s.side.iter().enumerate() {
            if side != b {
                continue;
            }
            let forward = [-e(p, y, -b), e(p, j, -b)];
            let reverse = forward.map(|x| -x);
            if !a.wanted.contains(forward.as_slice()) && !a.wanted.contains(reverse.as_slice()) {
                continue;
            }
            let term = format!("eq{p}_{j}");
            a.step(format!(
                "have {term} := {name}.misses {k} {lo} {near} {} c{j} h{p}",
                red(d)
            ));
            if b != 2 {
                a.step(format!("rw [bd k] at {term}"));
            }
            a.add(format!("HiddenRules.implies {term}.mp"), &forward);
            a.add(format!("LengthRules.contra {term}.mpr"), &reverse);
        }
    }
}
