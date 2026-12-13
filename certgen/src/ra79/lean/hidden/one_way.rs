//! Sample a path and its chord from the same coupling. The three samples
//! retain their target choices on the original probe columns.
use super::*;

pub(super) fn build(
    a: &mut Proof,
    sample: &Sample,
    requests: &[(usize, usize, i32, i32)],
    name: &str,
) -> (String, String) {
    let forced = name == "forced";
    let negative = name == "negative";
    let (file, theorem) = match name {
        "forced" => ("OneWayForced", FORCED),
        "negative" => ("OneWayNegative", NEGATIVE),
        _ => ("OneWayPositive", POSITIVE),
    };
    let n = sample.side.len();
    let e = edge(n);
    let early = sample.children.last().unwrap().1 + 2;
    let (x, base) = if forced || negative {
        (n, n + 3)
    } else {
        (n + requests.len(), n)
    };
    let other = if forced { 9 } else { 3 };
    for (i, j, w) in [(5, 1, 6), (0, other, 7)] {
        a.step(format!("have f{w} := s{w}.free"));
        a.step(format!("have wl{w} := (JointPath.ofSeparator k (Eq.refl (first M p{i} p{j})) s{w}.left s{w}.right).sides.2.2"));
        a.step(format!("have w{w} := lateWindow k h{j} s{w}.left wl{w}"));
        a.joint(i, w, 2, &format!("(orderedJoint s{w}.left)"));
        a.joint(w, j, 2, &format!("wl{w}"));
        a.marks(w);
    }
    a.joint(0, 8, 1, "path.sides.2.1");
    a.joint(8, 1, 1, "path.sides.2.2");
    for &(i, j, s) in &sample.children[2..] {
        let w = j + 1;
        let b = blue(-sample.side[j]);
        if !(negative && j == 13) {
            a.step(format!(
                "obtain ⟨p{j},p{w},v{j}⟩ := conditional (M := M) p{i} {b} {}",
                red(s)
            ));
        }
        a.step(format!("have c{j} := v{j}.mixed"));
        if i == 8 {
            a.step(format!("have f{w} := c{j}.wl.escapesLeft {b} c{j}.lo"));
            a.step(format!("have h{j} := c{j}.lo"));
            if sample.side[j] == 2 {
                a.step(format!("rw [bd k] at h{j}"));
            }
            a.joint(8, w, -sample.side[j], &format!("c{j}.hw"));
            a.joint(w, j, -sample.side[j], &format!("c{j}.wl"));
        } else if sample.side[i] == 2 {
            a.step(format!("have h{j} := c{j}.lo"));
            a.step(format!("have a{w} := c{j}.arch h{i}"));
        } else {
            a.step(format!("have a{w} := c{j}.backArch k {} h{i}", red(s)));
            a.step(format!("have h{j} := a{w}.hi"));
        }
    }
    a.start(early);
    retained_path(a, sample, x, early);
    if negative {
        a.add("fail", &[-e(3, 0, 1), -e(0, 3, -1)]);
        a.add("hit", &[-e(1, 13, 2), -e(13, 1, -2)]);
        splits(a, n, &[(0, 3, "s7"), (5, 1, "s6")]);
    }
    for (q, &(i, j, r, s)) in (base..).zip(requests) {
        let (leg, colour) = match (i, j) {
            (i, j) if i == x && j == x + 1 => ("jxy".into(), "(br k)"),
            (i, j) if i == x && j == x + 2 => ("jxz".into(), ""),
            (i, j) if i == x + 2 && j == x + 1 => ("jzy".into(), ""),
            (15, 16) if negative => ("(t16.backSide k)".into(), "k"),
            (17, 18) if negative => ("(t18.side.revBlue k)".into(), "(br k)"),
            (i, j) if i >= n => (format!("(orderedJoint t{j}.mark)"), "k"),
            (i, j) if sample.side[i] == 2 => (format!("a{j}.hw"), "k"),
            _ => (format!("(a{j}.wl.revBlue k)"), "(br k)"),
        };
        if s != -2 {
            a.witness(q, (i, j, r, s), &leg, colour);
            continue;
        }
        // The x to z edge requests the opposite red and the reverse blue.
        a.step(format!(
            "obtain ⟨p{q},q{q}⟩ := {leg}.witnessRowOfLegal (a := 3 - d) (b := 7 - b)"
        ));
        a.block(
            "  (by rcases r with rfl|rfl <;> decide) (by rcases k with rfl|rfl <;> decide)
  (by rcases r with rfl|rfl <;> rcases k with rfl|rfl <;> decide)",
        );
        for (row, d, side) in [(i, r, 1), (j, s, 2)] {
            for (u, v, w) in BAD {
                if u != d {
                    continue;
                }
                for k in 0..n {
                    a.add(
                        format!("leftRev {} (q{q} p{k}).{side}", forbidden(u, v, w)),
                        &[-e(row, k, w), -e(q, k, v)],
                    );
                }
            }
        }
    }
    facts(
        a,
        n,
        &[
            (0, 1, 1, "o.forward"),
            (1, 0, 2, "o.backward"),
            (0, 7, 2, "s7.left"),
            (other, 7, -2, "s7.right"),
            (5, 6, 2, "s6.left"),
            (1, 6, -2, "s6.right"),
        ],
    );
    if forced {
        facts(a, n, &[(0, 3, -2, "miss")]);
    } else if !negative {
        facts(a, n, &[(0, 3, -1, "hn"), (3, 0, 1, "nh")]);
    }
    (
        file.into(),
        header(
            "A coupled path at a one-way crossing",
            "OrderedRetained\npublic import Solution.Theory.RA79.Reciprocity",
        ) + theorem
            + ONE_WAY,
    )
}

fn retained_path(a: &mut Proof, sample: &Sample, x: usize, early: usize) {
    let e = edge(sample.side.len());
    let groups = [0, 1, 8].map(|i| {
        sample
            .copies
            .iter()
            .copied()
            .filter(|c| c.0 == i)
            .collect::<Vec<_>>()
    });
    a.step("obtain ⟨x,y,z,g0,g1,g8,exy,exz,ezy⟩ := path.sample");
    for (i, group) in [0, 1, 8].into_iter().zip(&groups) {
        let predicate = group
            .iter()
            .rev()
            .map(|&(_, j, _, u, _)| {
                if j == u {
                    format!("(fix{j} F{early})")
                } else {
                    format!("(v{j}.retain F{early})")
                }
            })
            .reduce(|v, s| format!("({s}.and {v})"))
            .unwrap_or_else(|| format!("(genericRow M p{i} F{early})"));
        a.step(format!("  {predicate}"));
    }
    path(a, x, [-2, 1, 1]);
    for ((i, t), group) in [(0, x), (1, x + 1), (8, x + 2)].into_iter().zip(&groups) {
        if group.is_empty() {
            a.inherit(t, i, early, &format!("g{i}"));
        }
        for (q, &(_, j, d, u, w)) in group.iter().enumerate() {
            let access = format!(
                "g{i}{}{}",
                ".2".repeat(q),
                if q + 1 < group.len() { ".1" } else { "" }
            );
            let names = if u != j {
                format!("p{u},")
            } else {
                String::new()
            };
            a.step(format!("obtain ⟨{names}p{w},t{w}⟩ := {access}"));
            if q == 0 {
                a.inherit(t, i, early, &format!("t{w}.oldP"));
            }
            let high = sample.side[u] == 2;
            if u != j {
                a.inherit(u, j, early, &format!("t{w}.oldU"));
                let accessor = if high { "backTarget k" } else { "target" };
                a.step(format!("have h{u} := t{w}.{accessor}"));
                a.step(format!(
                    "have f{u} := h{u}.escapes {}",
                    blue(sample.side[u])
                ));
            }
            a.inherit(w, j + 1, early, &format!("t{w}.oldV"));
            a.add(format!("unitEq t{w}.sign"), &[e(t, u, d)]);
            a.add(format!("unitEq t{w}.mark"), &[e(t, w, -sample.side[u])]);
            a.step(format!("have f{w} := t{w}.free"));
            let window = if high { "backWindow" } else { "window" };
            a.step(format!("have w{w} := t{w}.{window} k"));
            a.joint(w, u, -sample.side[u], &format!("t{w}.side"));
            a.marks(w);
        }
    }
}
