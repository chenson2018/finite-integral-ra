//! Two components with prescribed longest paths.
use super::*;

struct Layout {
    pins: [(usize, usize, usize, usize); 4],
    extras: Vec<(usize, usize)>,
    parts: Vec<usize>,
    origin: Vec<usize>,
    nodes: Vec<String>,
    members: Vec<Vec<usize>>,
    group: Vec<usize>,
}

impl Layout {
    fn new(n: usize, m: usize, ext: usize, probes: usize) -> Self {
        let count = n + m + 2 * ext;
        let pins = [
            (0, 1, 2, 3),
            (n - 1, n - 2, n - 3, n - 4),
            (n, n + 1, n + 2, n + 3),
            (n + m - 1, n + m - 2, n + m - 3, n + m - 4),
        ];
        let extras: Vec<_> = (n + m..count).step_by(2).map(|i| (i, i + 1)).collect();
        let mut nodes: Vec<_> = (0..n).map(|i| format!("P {i}")).collect();
        nodes.extend((0..m).map(|i| format!("Q {i}")));
        nodes.extend((0..2 * ext).map(|i| format!("X{i}")));
        let mut parts = vec![0; n];
        parts.extend(vec![1; m]);
        parts.extend((0..2 * ext).map(|i| 2 + i / 2));
        let mut origin = vec![0, n];
        origin.extend(extras.iter().map(|&(i, _)| i));
        let members = (0..count).map(|i| vec![i]).collect();
        Self {
            pins,
            extras,
            parts,
            origin,
            nodes,
            members,
            group: (0..probes).collect(),
        }
    }

    fn member(&mut self, i: usize, x: usize) {
        self.members[i].push(x);
        self.group[x] = i;
    }

    fn reach(&self, i: usize) -> String {
        let p = self.parts[i];
        let steps = i - self.origin[p];
        if p < 2 {
            format!("({}.reach (i := {steps}) (by decide))", ["A", "B"][p])
        } else if steps == 0 {
            ".rfl".into()
        } else {
            format!("edge{}.reachable", i - 1)
        }
    }
}

fn adjacent(i: usize, j: usize) -> String {
    if i < j {
        format!("edge{i}")
    } else {
        format!("edge{j}.symm")
    }
}

pub(super) fn build(a: &mut Proof, s: &Sample, case: &str) -> Result<String> {
    let n: usize = case[..1].parse()?;
    let m: usize = case[1..2].parse()?;
    let ext = match case {
        "55d2" => 2,
        "661" => 1,
        _ => 0,
    };
    let down = case.contains('d');
    let mut layout = Layout::new(n, m, ext, s.side.len());
    let nodes = &layout.nodes;
    let count = nodes.len();
    let mut text = header(
        &format!("Two disjoint longest paths, test {case}"),
        "TwoTreesRules",
    )
    .replace(
        "open Filter Deletion Rules",
        "open Filter Deletion Rules CrossingGraph CrossingGraph.TwoTrees",
    );
    write!(text,"theorem CrossingGraph.TwoTrees.fail{case} {{X : Type*}} [Nonempty X] {{M : code.Rep X}} {{base : ℕ}}
    (t : Blue base) (no : ¬ HasSix M base) {{P Q : ℕ → Node M base}}
    (A : Longest P {}) (B : Longest Q {})
    (split01 : ¬ (graph M base).Reachable (P 0) (Q 0))
    (orient : side (Q 0) = {}side (P 0))",n-1,m-1,if down {"7 - "}else{""})?;
    for (idx, &(i, j)) in layout.extras.iter().enumerate() {
        let h = idx + 2;
        let (x, y) = (&nodes[i], &nodes[j]);
        write!(
            text,
            "
    {{{x} {y} : Node M base}} (tip{i} : Tip {x} {y} ∨ Tip {y} {x})
    (side{i} : side {x} = side (P 0))"
        )?;
        for k in 0..h {
            write!(
                text,
                "\n    (split{k}{h} : ¬ (graph M base).Reachable ({}) {x})",
                nodes[layout.origin[k]]
            )?;
        }
    }
    text += " : False := by\n";
    a.step("let b := side (P 0)");
    a.step("have k := side_blue t (P 0)");
    for (z, &(i, j, _, _)) in layout.pins.iter().enumerate() {
        let src = ["A", "A.reverse", "B", "B.reverse"][z];
        a.step(format!(
            "have tip{i} : Tip ({}) ({}) := {src}.startTip t no",
            nodes[i], nodes[j]
        ));
        a.step(format!(
            "obtain ⟨d{i},r{i},left{i},right{i}⟩ := {src}.startFixed t no (by decide)"
        ));
    }
    a.step("let d := 3 - d0");
    a.step("have r : Red d := rr r0");
    for (i, node) in nodes.iter().enumerate().take(n + m) {
        let p = layout.parts[i];
        let step = i - layout.origin[p];
        a.step(format!(
            "have side{i} : side ({node}) = {} := by",
            label(s.side[i])
        ));
        if p != 0 && step == 0 {
            a.step("  exact orient");
            continue;
        }
        a.step(format!(
            "  have h := {}.parity t (i := {step}) (by decide)",
            ["A", "B"][p]
        ));
        if p != 0 {
            a.step("  rw [orient] at h");
        }
        a.step(if p != 0 && down && step % 2 == 1 {
            "  exact h.trans (bd k)"
        } else {
            "  exact h"
        });
    }
    for &(i, j) in &layout.extras {
        a.step(format!(
            "have edge{i} := tip{i}.elim (fun h ↦ h.1) (fun h ↦ h.1.symm)"
        ));
        a.step(format!(
            "have side{j} := (opposite t edge{i}).trans (congrArg (7 - ·) side{i})"
        ));
    }
    for i in 0..n + m - 1 {
        if i + 1 == n {
            continue;
        }
        let p = layout.parts[i];
        a.step(format!(
            "have edge{i} := {}.edge {} (by decide)",
            ["A", "B"][p],
            i - layout.origin[p]
        ));
    }
    // The leaf classes are represented by directed squares except in
    // case 65, where both conditional companions are retained instead.
    let ends = layout.pins.map(|(i, j, _, _)| (i, j));
    if case != "65" {
        for (z, (i, j)) in ends.into_iter().chain(layout.extras.clone()).enumerate() {
            let u = count + 2 * z;
            let v = u + 1;
            layout.member(i, u);
            layout.member(j, v);
            let src = if i < n + m {
                format!("tip{i}.square t r")
            } else {
                format!("TwoTrees.square t r tip{i}")
            };
            a.step(format!("obtain ⟨p{i},p{j},p{u},p{v},rep{i},rep{j},rep{u},rep{v},j{i}_{j},j{u}_{j},j{u}_{v},j{i}_{v}⟩ := {src}"));
            for (x, y, d) in [(i, j, 1), (u, j, -1), (u, v, 1), (i, v, -1)] {
                a.joint(x, y, d, &format!("j{x}_{y}"));
            }
        }
    }
    for (i, members) in layout.members.iter().enumerate() {
        if members.len() == 1 {
            a.step(format!(
                "obtain ⟨p{i},rep{i}⟩ := represents.exists ({})",
                layout.nodes[i]
            ));
        }
        for u in members {
            a.step(format!("have h{u} := rep{u}.atEnd"));
            a.step(format!("rw [side{i}] at h{u}"));
        }
    }
    for &(i, u, d) in &s.children {
        let &(_, j) = ends
            .iter()
            .find(|&&(x, _)| x == i)
            .context("expected a path endpoint")?;
        layout.member(j, u);
        a.step(format!(
            "obtain ⟨p{u},_,c{u}⟩ := mixed (M := M) p{i} {} {}",
            blue(s.side[i]),
            red(d)
        ));
        a.step(format!(
            "have rep{u} := TwoTrees.replace t tip{i} rep{i} rep{j} side{i} c{u}.lo ⟨_,{},c{u}.hl⟩",
            red(d)
        ));
        a.step(format!("have h{u} := rep{u}.atEnd"));
        a.step(format!("rw [side{j}] at h{u}"));
        if s.side[i] == 2 {
            a.joint(i, u, d, &format!("c{u}.hl"));
        } else {
            a.step(format!("have rev{u} := c{u}.hl.revRed {}", red(d)));
            if d == -1 {
                a.step(format!("rw [rd r] at rev{u}"));
            }
            a.joint(u, i, -d, &format!("rev{u}"));
        }
    }
    for &(h, l, w, _) in &s.returns {
        let edge = adjacent(layout.group[h], layout.group[l]);
        separation(a, h, l, w, format!("(rep{h}.neighbour rep{l} t {edge}).2"));
    }
    // The blue legs use a fresh separating middle. Only the signed edge
    // uses the conditional coupling proved above.
    a.sample.children.clear();
    for r in &mut a.sample.returns {
        r.3 = 0;
    }
    a.make(0);
    if !s.children.is_empty() {
        a.sample.children.clone_from(&s.children);
        for &(_, _, w, _) in &s.returns {
            a.marks(w);
        }
    }
    comparisons(a, s, &layout);
    for &(h, l, w, _) in &s.returns {
        a.legs.insert((h, w), format!("a{w}.hw"));
        a.legs.insert((l, w), format!("(orderedJoint s{w}.right)"));
    }
    for (idx, &(i, j, r, t)) in s.witnesses.iter().enumerate() {
        let colour = blue(if s.side[j] != 0 { s.side[j] } else { s.side[i] });
        a.witness(
            s.side.len() + idx,
            (i, j, r, t),
            &a.legs[&(i, j)].clone(),
            colour,
        );
    }
    leaves(a, s, &layout);
    Ok(text)
}

fn comparisons(a: &mut Proof, s: &Sample, layout: &Layout) {
    let e = edge(s.side.len());
    let members = &layout.members;
    for (i, xs) in members.iter().enumerate() {
        for &x in xs {
            for &y in xs {
                a.add(
                    format!("unitEq (TwoTrees.same t rep{x} rep{y} side{i})"),
                    &[e(x, y, s.side[i])],
                );
            }
        }
    }
    for i in 0..members.len() {
        for j in i + 1..members.len() {
            if s.side[i] == s.side[j] {
                continue;
            }
            let (p, q) = (layout.parts[i], layout.parts[j]);
            if p == q && j == i + 1 {
                for &x in &members[i] {
                    for &y in &members[j] {
                        for (u, v) in [(x, y), (y, x)] {
                            let edge = adjacent(layout.group[u], layout.group[v]);
                            let leg = format!("(rep{u}.neighbour rep{v} t {edge}).2");
                            let term = if s.side[u] == 2 {
                                format!("{leg}.redFirst k h{u} h{v}")
                            } else {
                                format!("{leg}.redFirst (br k) h{u} (by rw [bd k]; exact h{v})")
                            };
                            a.add(
                                format!("rb ({term}) {}", blue(s.side[v])),
                                &[-e(u, v, s.side[v])],
                            );
                        }
                    }
                }
                continue;
            }
            let src = if p == q {
                format!(
                    "absent {}.toSegment t no {} {} (by decide) (by decide)",
                    ["A", "B"][p],
                    i - layout.origin[p],
                    j - layout.origin[p]
                )
            } else {
                format!(
                    "TwoTrees.apart split{p}{q} {} {}",
                    layout.reach(i),
                    layout.reach(j)
                )
            };
            a.step(format!("have na{i}_{j} := {src}"));
            for &x in &members[i] {
                for &y in &members[j] {
                    let (h, l) = if s.side[x] == 2 { (x, y) } else { (y, x) };
                    let absent = if x == h {
                        format!("na{i}_{j}")
                    } else {
                        format!("(fun u ↦ na{i}_{j} u.symm)")
                    };
                    let term = format!("miss{x}_{y}");
                    a.step(format!(
                        "have {term} := TwoTrees.missing t rep{h} rep{l} side{} side{} k {absent}",
                        layout.group[h], layout.group[l]
                    ));
                    for (u, v, leg) in [(h, l, 1), (l, h, 2)] {
                        a.add(format!("unitEq {term}.{leg}"), &[e(u, v, s.side[v])]);
                        a.legs
                            .insert((u, v), format!("(orderedJoint {term}.{leg})"));
                    }
                }
            }
        }
    }
}

fn leaves(a: &mut Proof, s: &Sample, layout: &Layout) {
    let members = &layout.members;
    let e = edge(s.side.len());
    a.add("unitEq (carry (left0.flip r0) rep2 rep1)", &[e(2, 1, 1)]);
    for (i, j, u, v) in layout.pins {
        let edge = adjacent(j, u);
        for &x in &members[i] {
            let why = format!("(nearby t tip{i} {edge} rep{x} rep{j} rep{u} side{i})");
            a.add(format!("unitEq {why}.1"), &[e(x, u, s.side[i])]);
            a.add(format!("unitEq {why}.2"), &[e(u, x, s.side[i])]);
        }
        let reference = format!("(carry (left{i}.flip r{i}) rep{u} rep{j})");
        for y in [j, v] {
            for &x in &members[y] {
                for (p, q) in [(x, u), (u, x)] {
                    let opposite = (p == x) == (y == j);
                    let mut source = if y == j {
                        format!("left{i}")
                    } else {
                        format!("right{i}")
                    };
                    if !opposite {
                        source = format!("({source}.flip r{i})");
                    }
                    let dest = format!("(carry {source} rep{p} rep{q})");
                    for d in R {
                        let reason = if opposite {
                            format!("{} r{i} r", if d == 1 { "turn" } else { "turnBack" })
                        } else {
                            format!("TwoTrees.agree (e := {})", label(d))
                        };
                        a.add(
                            format!("{reason} {reference} {dest}"),
                            &[-e(u, j, d), e(p, q, if opposite { -d } else { d })],
                        );
                    }
                }
            }
        }
    }
    let ends = layout.pins.map(|(i, j, _, _)| (i, j));
    for &(h, l, w, _) in &s.returns {
        let (i, j) = (layout.group[h], layout.group[l]);
        let extra = layout.extras.contains(&(i, j));
        let tip = if extra {
            format!("tip{i}")
        } else if ends.contains(&(i, j)) {
            format!("(.inl tip{i})")
        } else if ends.contains(&(j, i)) {
            format!("(.inr tip{j})")
        } else {
            continue;
        };
        let mut marks = HashMap::from([(h, format!("s{w}.left")), (l, format!("s{w}.right"))]);
        for (ix, &x) in members[i].iter().enumerate() {
            for (iy, &y) in members[j].iter().enumerate() {
                if (s.children.is_empty() && ix != iy) || (x == h && y == l) {
                    continue;
                }
                let mark = format!("mark{w}_{x}_{y}");
                a.step(format!(
                    "have {mark} := markedBoth t {tip} rep{h} rep{l} rep{x} rep{y} side{i} k s{w}"
                ));
                marks.insert(x, format!("{mark}.1"));
                marks.insert(y, format!("{mark}.2"));
            }
        }
        for (&x, mk) in &marks {
            a.add(format!("unitEq {mk}"), &[e(x, w, s.side[x])]);
        }
        if !extra {
            continue;
        }
        for &x in &members[i] {
            for &y in &members[j] {
                let u = members[i][usize::from(x == i)];
                let v = members[j][usize::from(y == j)];
                let rule = if (x == i) == (y == j) {
                    "avoid"
                } else {
                    "avoidOther"
                };
                a.step(format!(
                    "have sep{x}_{y} := reorient h{x} h{y} s{w}.free {} {}",
                    marks[&x], marks[&y]
                ));
                a.step(format!("have avoid{x}_{y} := TwoTrees.{rule} k r sep{x}_{y} h{u} h{v} {} {} j{x}_{y} j{u}_{y} j{x}_{v}",marks[&u],marks[&v]));
                for z in 0..a.rows {
                    for d in R {
                        for t in R {
                            a.add(
                                format!("prohibit {} {} (avoid{x}_{y} p{z})", red(d), red(t)),
                                &[-e(z, x, d), -e(z, y, t)],
                            );
                        }
                    }
                }
            }
        }
    }
}
