use super::*;
use std::collections::BTreeSet;

fn adjacent(i: usize, j: usize) -> String {
    if i < j {
        format!("ed{i}_{j}")
    } else {
        format!("ed{j}_{i}.symm")
    }
}

pub(super) fn build(a: &mut Proof, s: &Sample, case: &str) -> Result<String> {
    let (_, edges, adj) = paths::island_graph(case);
    let m: usize = case[..1].parse()?;
    let extra = case.ends_with('L');
    let n = if extra { 1 } else { case[1..].parse()? };
    let count = adj.len();
    let e = edge(s.side.len());
    let mut text = header(
        &format!("A path with isolated edges, test {case}"),
        "IslandRules",
    )
    .replace(
        "open Filter Deletion Rules",
        "open Filter Deletion Rules CrossingGraph CrossingGraph.Islands CrossingGraph.TwoTrees",
    );
    writeln!(text,"theorem CrossingGraph.Islands.test{case} {{X : Type*}} [Nonempty X] {{M : code.Rep X}}
    {{base b : ℕ}} {{V : Fin {count} → Node M base}} (t : Blue base) (a : PathWithCells {m} {extra} {n} V b) : False := by")?;
    a.step("have k := a.blue");
    for i in 0..count {
        let b = label(s.side[i]);
        a.step(format!("obtain ⟨p{i},rep{i}⟩ := represents.exists (V {i})"));
        a.step(format!("have side{i} : side (V {i}) = {b} := a.sides {i}"));
        a.step(format!(
            "have h{i} : AtEnd M {b} p{i} := by rw [← side{i}]; exact rep{i}.atEnd"
        ));
    }
    for (i, j) in edges {
        a.step(format!(
            "have ed{i}_{j} := (a.edges {i} {j}).mpr (by decide)"
        ));
    }
    for (i, u) in adj.iter().enumerate() {
        if u.len() == 1 {
            a.step(format!(
                "have leaf{i} := Islands.leaf a {i} {} (by decide)",
                u.first().unwrap()
            ));
        }
    }
    for (i, u) in adj.iter().enumerate() {
        for j in i + 1..count {
            if s.side[i] == s.side[j] || u.contains(&j) {
                continue;
            }
            a.step(format!("have na{i}_{j} : ¬ (graph M base).Adj (V {i}) (V {j}) := fun g ↦ (by decide : ¬ cellsAdj {m} {extra} {i} {j}) ((a.edges {i} {j}).mp g)"));
            let ne = if s.side[i] == 2 {
                "neqB k"
            } else {
                "(neqB k).symm"
            };
            a.step(format!(
                "have diff{i}_{j} := apartNe t (by rw [side{i},side{j}]; exact {ne}) na{i}_{j}"
            ));
            a.step(format!(
                "have miss{i}_{j} := PathTests.missing h{j} (diff{i}_{j}.miss rep{i} rep{j})"
            ));
            a.legs.insert((i, j), format!("(orderedJoint miss{i}_{j})"));
        }
    }
    // Orient every four-vertex path beginning at a leaf.
    for (i, u) in adj.iter().enumerate() {
        if u.len() != 1 {
            continue;
        }
        let j = *u.first().unwrap();
        for &h in &adj[j] {
            if h == i {
                continue;
            }
            for &v in &adj[h] {
                if v == j {
                    continue;
                }
                let key = format!("{i}_{j}_{h}_{v}");
                let absent = if i < v {
                    format!("na{i}_{v}")
                } else {
                    format!("(fun u ↦ na{v}_{i} u.symm)")
                };
                a.step(format!("obtain ⟨d{key},r{key},left{key},right{key}⟩ := leaf_fixed t leaf{i} {} {} {} {absent}",adjacent(i,j),adjacent(j,h),adjacent(h,v)));
                if (i, h, v) == (0, 2, 3) {
                    a.step(format!("let d := d{key}"));
                    a.step(format!("have r : Red d := r{key}"));
                    a.add(format!("unitEq (carry left{key} rep1 rep2)"), &[e(1, 2, 1)]);
                }
                let reference = format!("(carry (left{key}.flip r{key}) rep{h} rep{j})");
                for (p, q, leg) in [(j, h, "left"), (h, v, "right"), (v, h, "right")] {
                    let source = if p != v {
                        format!("{leg}{key}")
                    } else {
                        format!("(right{key}.flip r{key})")
                    };
                    for d in R {
                        let term = if p == v {
                            format!("TwoTrees.agree (e := {})", label(d))
                        } else {
                            format!("{} r{key} r", if d == 1 { "turn" } else { "turnBack" })
                        };
                        a.add(
                            format!("{term} {reference} (carry {source} rep{p} rep{q})"),
                            &[-e(h, j, d), e(p, q, if p == v { d } else { -d })],
                        );
                    }
                }
            }
        }
    }
    for &(h, l, w, d) in &s.returns {
        if d == 0 {
            separation(
                a,
                h,
                l,
                w,
                format!("(rep{h}.neighbour rep{l} t {}).2", adjacent(h, l)),
            );
        }
    }
    a.make(0);
    graph_witnesses(a, s, count);
    classes(a, s, &adj, m, extra);
    Ok(text)
}

fn classes(a: &mut Proof, s: &Sample, adj: &[BTreeSet<usize>], m: usize, extra: bool) {
    let count = adj.len();
    let e = edge(s.side.len());
    let mut classes: Vec<_> = (0..count).map(|i| (i, vec![(i, 0)])).collect();
    let mut fresh = (a.rows * s.side.len() * 4) as i32;
    for &(i, j, d) in &s.children {
        let opts = &adj[i];
        let choices: Vec<_> = opts
            .iter()
            .map(|&g| {
                fresh += 1;
                (g, fresh)
            })
            .collect();
        let clause: Vec<_> = choices.iter().map(|&(_, v)| v).collect();
        classes.push((j, choices));
        if !a.wanted.contains(&clause) {
            continue;
        }
        let names: Vec<_> = opts.iter().map(|u| format!("n{u}")).collect();
        let prop = opts
            .iter()
            .map(|u| format!("¬ represents (V {u}) p{j}"))
            .collect::<Vec<_>>()
            .join(" → ");
        a.step(format!("have choices{j} : {prop} → False := by"));
        a.step(format!("  intro {}", names.join(" ")));
        a.step(format!(
            "  obtain ⟨w,g,h⟩ := companion a t {} {i} rep{i} side{i} {} c{j}",
            blue(s.side[i]),
            red(d)
        ));
        let cover = opts
            .iter()
            .map(|u| format!("w = {u}"))
            .collect::<Vec<_>>()
            .join(" ∨ ");
        a.step(format!(
            "  have all : ∀ w : Fin {count}, cellsAdj {m} {extra} {i} w.val → {cover} := by decide"
        ));
        a.step(format!(
            "  rcases all w g with {}",
            vec!["rfl"; opts.len()].join("|")
        ));
        for z in names {
            a.step(format!("  · exact {z} h"));
        }
        a.add(format!("choices{j}"), &clause);
    }
    // Each nonconstant membership becomes an extra premise of the rule.
    let mut prepared = HashSet::new();
    for (pos, &(i, ref left)) in classes.iter().enumerate() {
        for &(j, ref right) in &classes[pos + 1..] {
            for &(g, u) in left {
                for &(h, v) in right {
                    let prefix: Vec<_> =
                        [u, v].into_iter().filter(|&x| x != 0).map(|x| -x).collect();
                    let fixed = if u != 0 {
                        String::new()
                    } else if v != 0 {
                        format!(" rep{i}")
                    } else {
                        format!(" rep{i} rep{j}")
                    };
                    let add = |a: &mut Proof, term: String, row: &[i32]| {
                        a.add(term + &fixed, &[prefix.as_slice(), row].concat())
                    };
                    if s.side[i] == s.side[j] {
                        let (p, q) = if adj[g].is_subset(&adj[h]) {
                            (g, h)
                        } else if adj[h].is_subset(&adj[g]) {
                            (h, g)
                        } else {
                            continue;
                        };
                        let key = format!("comp{g}_{h}");
                        if prepared.insert((g, h)) {
                            let flip = if p != g { ".flip" } else { "" };
                            a.step(format!("have {key} := (apartComp t (Islands.sub a {p} {q} (by decide))){flip}"));
                        }
                        add(a, format!("{key}.left p{i} h{j}"), &[e(i, j, s.side[j])]);
                        add(a, format!("{key}.right p{j} h{i}"), &[e(j, i, s.side[i])]);
                    } else if !adj[g].contains(&h) {
                        let why = if g < h {
                            format!("diff{g}_{h}")
                        } else {
                            format!("diff{h}_{g}.flip")
                        };
                        add(a, format!("{why}.left p{i} h{j}"), &[e(i, j, s.side[j])]);
                    } else {
                        let edge = adjacent(g, h);
                        add(
                            a,
                            format!("Islands.hit t {edge} {} p{i} p{j}", blue(s.side[j])),
                            &[-e(i, j, s.side[j])],
                        );
                        if adj[g].len() == 1 && adj[h].len() == 1 {
                            for z in 0..a.rows {
                                add(
                                    a,
                                    format!(
                                        "Islands.common t leaf{g} leaf{h} {edge} p{z} h{i} h{j}"
                                    ),
                                    &[e(z, i, s.side[i]), e(z, j, s.side[j])],
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}
