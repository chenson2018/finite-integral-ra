//! Ordinary samples, retained companions and hidden-pair tests.
use super::*;
mod preambles;
use preambles::*;
mod one_way;
mod partners;

pub(super) fn emit(name: &str, key: &str, data: Certificate) -> Result<Modules> {
    let (mut sample, roots, hints) = inputs(name, key, data)?;
    let requests = std::mem::take(&mut sample.witnesses);
    sample.extra += requests.len();
    // The four middle probes with uncertain targets have separate mark rules.
    if matches!(name, "partners" | "double_miss") {
        sample.returns.retain(|&(_, _, w, _)| {
            !sample
                .children
                .iter()
                .any(|&(i, j, _)| i == 2 && w == j + 1)
        });
        sample.overlap = true;
    }
    let mut a = Proof::new(&sample, roots, hints);
    let (file, text) = match name {
        "exclude" => {
            exclude(&mut a, &sample);
            (
                "HiddenExclude".to_owned(),
                header("Exclusion of a hidden pair", "HiddenExcludeRules") + EXCLUDE,
            )
        }
        "partners" | "double_miss" => partners::build(&mut a, &sample, &requests, name, key),
        "negative" | "positive" | "forced" => one_way::build(&mut a, &sample, &requests, name),
        _ => anyhow::bail!("unknown hidden-pair search {name}"),
    };
    Ok(vec![(file, a.finish(text)?)])
}

fn facts(a: &mut Proof, n: usize, units: &[(usize, usize, i32, &str)]) {
    let e = edge(n);
    for &(i, j, d, u) in units {
        a.add(format!("unitEq {u}"), &[e(i, j, d)]);
    }
}

fn splits(a: &mut Proof, n: usize, pairs: &[(usize, usize, &str)]) {
    let e = edge(n);
    for &(i, j, u) in pairs {
        a.add(
            format!("splitRed r ({u}.hits k).1"),
            &[e(i, j, 1), e(i, j, -1)],
        );
        a.add(
            format!("splitRed r ({u}.hits k).2"),
            &[e(j, i, 1), e(j, i, -1)],
        );
    }
}

fn path(a: &mut Proof, x: usize, labels: [i32; 3]) {
    for (i, p) in (x..).zip(['x', 'y', 'z']) {
        a.step(format!("let p{i} : Ultrafilter X := pure {p}"));
    }
    for ((i, j, p, q), s) in [
        (x, x + 1, 'x', 'y'),
        (x, x + 2, 'x', 'z'),
        (x + 2, x + 1, 'z', 'y'),
    ]
    .into_iter()
    .zip(labels)
    {
        a.step(format!(
            "have j{p}{q} := orderedJoint ((firstPurePure M {p} {q}).trans e{p}{q})"
        ));
        a.joint(i, j, s, &format!("j{p}{q}"));
    }
}

fn exclude(a: &mut Proof, sample: &Sample) {
    let n = sample.side.len();
    let e = edge(n);
    a.start(13);
    facts(
        a,
        n,
        &[
            (0, 1, -2, "hidden.forward"),
            (1, 0, 2, "hidden.backward"),
            (0, 3, 1, "ha"),
            (3, 0, 1, "ah"),
            (0, 4, 2, "left.left"),
            (3, 4, -2, "left.right"),
            (1, 5, -1, "lb"),
            (5, 1, -1, "bl"),
            (1, 6, -2, "right.right"),
            (5, 6, 2, "right.left"),
            (2, 0, 1, "wh"),
            (2, 1, -1, "wl"),
            (1, 4, -1, "ls"),
        ],
    );
    for &(i, j, d) in &sample.children {
        a.add(
            format!("fun eq ↦ rb (m{j} eq) {}", blue(sample.side[i])),
            &[-e(i, j, -d), -e(j, i, sample.side[i])],
        );
    }
    a.block(
        "obtain ⟨x,p13,p14,t13⟩ := (v7.retain F13).exists
let p23 : Ultrafilter X := pure x",
    );
    a.copy(23, Some(0), 7, 13, 13, -1);
    a.block(
        "have f13 := h13.escapes (br k)
have w14 := t13.window k",
    );
    a.marks(14);
    a.prefix(15);
    a.block(
        "obtain ⟨y,⟨p15,p16,t15⟩,xy⟩ := ((v9.retain F15).and (HiddenRules.incoming M p1 x)).exists
let p24 : Ultrafilter X := pure y",
    );
    a.copy(24, Some(1), 9, 15, 15, 1);
    a.block(
        "have f15 := h15.escapes k
have w16 := t15.backWindow k",
    );
    a.joint(16, 15, -2, "t15.side");
    a.marks(16);
    a.prefix(17);
    a.block(
        "obtain ⟨z,row,xz,yz⟩ := ((HiddenRules.lateRow M p5 F17).and
  ((HiddenRules.incoming M p5 x).and (HiddenRules.incoming M p5 y))).exists
let p25 : Ultrafilter X := pure z",
    );
    a.inherit(25, 5, 17, "row");
    // For two fixed samples, the ordered label is in the column of the
    // later sample's source.
    for (i, j, p, name) in [(23, 24, 1, "xy"), (23, 25, 5, "xz"), (24, 25, 5, "yz")] {
        for k in 0..n {
            for (s, t, u) in BAD {
                a.add(
                    format!(
                        "Rules.forbid {} (HiddenRules.lateTriangle {name} p{k})",
                        forbidden(s, t, u)
                    ),
                    &[-e(i, p, s), -e(j, k, t), -e(i, k, u)],
                );
            }
        }
    }
    for (z, [i, j, s, t]) in (17..).zip(constraints::EXCLUDE_WITNESSES) {
        if i >= 0 {
            let (i, j) = (i as usize, j as usize);
            a.witness(z, (i, j, s, t), &a.legs[&(i, j)].clone(), "k");
            continue;
        }
        let name = if i == -1 { "xz" } else { "yz" };
        let i = (22 - i) as usize;
        a.step(format!(
            "obtain ⟨p{z},q{z}⟩ := HiddenRules.guarded k {} f5 {name}",
            red(s)
        ));
        if s == -1 {
            a.step(format!("rw [rd r] at q{z}"));
        }
        for (row, d, leg) in [(i, s, 1), (25, t, 2)] {
            for k in 0..n {
                for (x, y, u) in BAD {
                    if x == d {
                        a.add(
                            format!(
                                "fun g : first M p{i} p5 ≠ {} ↦ Rules.left {} (q{z} g p{k}).{leg}",
                                label(s),
                                forbidden(x, y, u)
                            ),
                            &[e(i, 5, s), -e(z, k, y), -e(row, k, u)],
                        );
                    }
                }
            }
        }
    }
}
