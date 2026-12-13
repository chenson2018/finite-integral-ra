//! Combine ordered comparisons (e) and occurrences (o) for every row.
//! Columns are representatives followed by edge separators. Witnesses
//! have rows but no columns. A pin follows four vertices from a leaf.
use super::*;

fn diff(d: i32) -> &'static str {
    if d == 1 {
        "(neqR r)"
    } else {
        "(neqR r).symm"
    }
}
fn small(d: i32) -> String {
    let h = if R.contains(&d) { "r" } else { "k" };
    format!("(by rcases {h} with rfl|rfl <;> decide)")
}
fn prepare(t: &Layout, out: &mut String) {
    let signs = &t.side;
    let m = signs.len();
    let width = m + t.edges.len();
    let (tip, sub, full) = if t.paired {
        ("a.tip", "a.sub", "a.full")
    } else {
        ("tip a", "Islands.sub a", "all")
    };
    let mut say = |s: String| writeln!(out, "  {s}").unwrap();
    say("have k := a.blue".into());
    for (i, &b) in signs.iter().enumerate() {
        say(format!(
            "have s{i} : side (V {i}) = {} := a.sides {i}",
            label(b)
        ));
        if t.isolated {
            let (letter, method) = if i % 2 == 0 { ("H", "h") } else { ("L", "l") };
            say(format!("let p{i} := (E {}).{letter}", i / 2));
            say(format!(
                "have g{i} : represents (V {i}) p{i} := {method} {}",
                i / 2
            ));
        } else {
            say(format!("obtain ⟨p{i},g{i}⟩ := represents.exists (V {i})"));
        }
        say(format!("have h{i} := g{i}.atEnd"));
        say(format!("rw [s{i}] at h{i}"));
        say(format!("have f{i} := h{i}.escapes {}", blue(b)));
    }
    for &(i, j) in &t.edges {
        say(format!("have e{i}{j} := (a.edges {i} {j}).mpr (by decide)"));
        say(format!("have e{j}{i} := e{i}{j}.symm"));
        if let Some(&d) = t.fixed.get(&(i, j)) {
            say(format!("have fix{j}{i} := fix{i}{j}.flip {}", red(d)));
            if d != 1 {
                say(format!("rw [rd r] at fix{j}{i}"));
            }
        }
    }
    for &(i, j) in &t.tips {
        say(format!(
            "have tip{i} := {tip} {i} {j} e{i}{j} (by decide) (by decide)"
        ));
    }
    for i in 0..m {
        for j in 0..m {
            if t.comp[i].contains(&j) {
                let way = if t.adj[i].is_subset(&t.adj[j]) {
                    format!(".inl ({sub} {i} {j}")
                } else {
                    format!(".inr ({sub} {j} {i}")
                };
                say(format!(
                    "have c{i}_{j} : Comparable (V {i}) (V {j}) := {way} (by decide))"
                ));
                say(format!("have a{i}_{j} : Islands.Apart (V {i}) (V {j}) := ⟨fun x y ↦ c{i}_{j}.miss t x y⟩"));
            } else if signs[i] != signs[j] && !t.adj[i].contains(&j) {
                let ne = if signs[i] == 2 {
                    "(neqB k)"
                } else {
                    "(neqB k).symm"
                };
                say(format!("have a{i}_{j} : Islands.Apart (V {i}) (V {j}) := Islands.apartNe t (by rw [s{i},s{j}]; exact {ne}) (mt (a.edges {i} {j}).mp (by decide))"));
            }
        }
    }
    for (index, &(i, j)) in t.edges.iter().enumerate() {
        let w = m + index;
        let (h, l) = if signs[i] == 2 { (i, j) } else { (j, i) };
        if t.isolated {
            say(format!("let p{w} := (E {index}).W"));
            say(format!("have sep{w} := (E {index}).sep"));
        } else {
            say(format!("obtain ⟨p{w},sep{w}⟩ := orderedSeparator k h{h} h{l} (Islands.red t e{h}{l} _ _ g{h} g{l})"));
        }
        say(format!("have f{w} := sep{w}.free"));
        say(format!("have w{w} := (sep{w}.arch k).window k"));
        if t.tips.contains(&(i, j)) || t.tips.contains(&(j, i)) {
            let side = if t.tips.contains(&(h, l)) {
                format!(".inl tip{h}")
            } else {
                format!(".inr tip{l}")
            };
            say(format!(
                "have st{w} := stamp t ({side}) s{h} k g{h} g{l} sep{w}"
            ));
        }
    }
    for &(i, j, u, v) in &t.pins {
        say(format!("have ne{i} : V {i} ≠ V {u} := fun h ↦ (by decide : ({i} : Fin {m}) ≠ {u}) (a.injective h)"));
        say(format!(
            "have gap{i} : ¬ (graph M base).Adj (V {i}) (V {v}) := mt (a.edges _ _).mp (by decide)"
        ));
        say(format!(
            "have next{i} := tip{i}.next t e{j}{u} e{u}{v} ne{i} gap{i} fix{u}{j} g{j} g{v}"
        ));
        let w = t.marker(u, v);
        let sep = if signs[u] == 2 {
            format!("sep{w}")
        } else {
            format!("⟨h{u},by rwa [bd k],f{w},sep{w}.right,sep{w}.left.trans (bd k).symm⟩")
        };
        say(format!("have sNext{i} : Separates M p{u} p{v} p{w} (side (V {i})) := by rw [s{i}]; exact {sep}"));
        say(format!("have nm{i} := (tip{i}.next_mark t e{j}{u} e{u}{v} ne{i} gap{i} g{j} g{u} g{v} sNext{i}).1.trans s{i}"));
    }
    for (b, g, ne) in [(2, "high", "(neqB k).symm"), (-2, "low", "(neqB k)")] {
        let indices = (0..m).filter(|&i| signs[i] == b);
        let args: String = indices
            .clone()
            .map(|i| format!("¬ Occurs P (V {i}) d → "))
            .collect();
        say(format!(
            "have {g} (P : Ultrafilter X) (d : ℕ) (z : Red d) : {args}False := by"
        ));
        say(format!(
            "  intro {}",
            indices
                .map(|i| format!("n{i}"))
                .collect::<Vec<_>>()
                .join(" ")
        ));
        say(format!(
            "  obtain ⟨x,e,u⟩ := Occurs.covers t {} z (M := M) P",
            blue(b)
        ));
        say(format!("  obtain ⟨i,rfl⟩ := {full} x"));
        say("  fin_cases i".into());
        for (i, &s) in signs.iter().enumerate() {
            say(if s == b {
                format!("  · exact n{i} u")
            } else {
                format!("  · exact {ne} (s{i}.symm.trans e)")
            });
        }
    }
    for (index, &(i, j, d, b)) in t.demands.iter().enumerate() {
        let p = width + index;
        let intro = format!("obtain ⟨p{p},j{i}_{p},j{j}_{p}⟩ := ");
        if t.isolated && (i >= width || i / 2 == j / 2 && j < m) {
            say(format!(
                "{intro}mixedDemand M k p{i} f{j} {} {} (by decide)",
                code(d),
                code(b)
            ));
            continue;
        }
        let g = if j >= m {
            format!("sep{j}.{}", if signs[i] == 2 { "left" } else { "right" })
        } else if t.fixed.contains_key(&(i, j)) {
            format!("TwoTrees.carry fix{i}{j} g{i} g{j}")
        } else {
            format!("(PathTests.missing h{j} (a{i}_{j}.miss g{i} g{j}))")
        };
        say(format!("have chord{p} := orderedJoint ({g})"));
        if t.isolated {
            let s = if j >= m { signs[i] } else { signs[j] };
            say(format!(
                "{intro}demand k {} {} {} chord{p} (by decide)",
                code(s),
                code(d),
                code(b)
            ));
        } else {
            say(format!("{intro}chord{p}.witness (a := {}) (b := {}) {} {} (by rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide)",label(d),label(b),small(d),small(b)));
        }
    }
}

pub(super) fn build(t: &Layout, out: &mut String) -> Formula {
    prepare(t, out);
    let mut f = Formula {
        distinct: true,
        ..Formula::default()
    };
    let signs = &t.side;
    let m = signs.len();
    let width = m + t.edges.len();
    let rows = width + t.demands.len();
    let e = |p, q, d| lit(width, p, q, d);
    let o = |p: usize, i, d| e(p + rows, i, d);
    for p in 0..rows {
        for (i, &s) in signs.iter().enumerate() {
            f.add(
                [o(p, i, 1), o(p, i, -1), o(p, i, s)],
                format!("present s{i} r p{p}"),
            );
            if p >= m {
                continue;
            }
            if t.comp[i].contains(&p) || (signs[p] != s && !t.adj[i].contains(&p)) {
                f.add([o(p, i, s)], format!("blue g{p} a{p}_{i} s{i}"));
                for d in R {
                    f.add([-o(p, i, d)], format!("missing t g{p} a{p}_{i} {}", red(d)));
                }
            } else if t.adj[i].contains(&p) {
                f.add([-o(p, i, s)], format!("notBlue t g{p} e{p}{i} s{i}"));
                if let Some(&d) = t.fixed.get(&(p, i)) {
                    f.add(
                        [-o(p, i, -d)],
                        format!("wrong t g{p} fix{p}{i} {}", diff(-d)),
                    );
                }
            }
        }
        for d in R {
            for (b, g) in [(2, "high"), (-2, "low")] {
                f.add(
                    (0..m)
                        .filter(|&i| signs[i] == b)
                        .map(|i| o(p, i, d))
                        .collect::<Vec<_>>(),
                    format!("{g} p{p} _ {}", red(d)),
                );
            }
        }
        for &(i, j) in &t.edges {
            for d in R {
                for a in R {
                    if t.tips.contains(&(i, j)) || t.tips.contains(&(j, i)) {
                        let (u, v, r, s) = if t.tips.contains(&(i, j)) {
                            (i, j, d, a)
                        } else {
                            (j, i, a, d)
                        };
                        f.add(
                            [-o(p, u, r), -o(p, v, s)],
                            format!("noTip t tip{u} {} {} p{p}", red(r), red(s)),
                        );
                    } else if d == a {
                        f.add(
                            [-o(p, i, d), -o(p, j, a)],
                            format!("edge t e{i}{j} {} p{p}", red(d)),
                        );
                    } else if t.fixed.get(&(i, j)).is_some_and(|&v| v != d) {
                        f.add(
                            [-o(p, i, d), -o(p, j, a)],
                            format!(
                                "fixed t e{i}{j} fix{i}{j} {} {} {} p{p}",
                                red(d),
                                red(a),
                                diff(d)
                            ),
                        );
                    }
                }
            }
            let branch = |z| {
                if t.comp[i].contains(&z) {
                    format!("(.inl c{i}_{z})")
                } else {
                    format!("(.inr c{j}_{z})")
                }
            };
            let neighbours = t.comp[i].union(&t.comp[j]);
            for &x in neighbours.clone() {
                for &y in neighbours.clone() {
                    f.add(
                        [
                            -o(p, i, signs[i]),
                            -o(p, j, signs[j]),
                            -o(p, x, 1),
                            -o(p, y, -1),
                        ],
                        format!(
                            "blocked t e{i}{j} s{i} s{j} r {} {} p{p}",
                            branch(x),
                            branch(y)
                        ),
                    );
                }
            }
        }
        for &(i, j, u, v) in &t.pins {
            let fixed = t.fixed[&(u, j)];
            for (k, (d, s, q)) in BAD.into_iter().enumerate() {
                if s == fixed {
                    f.add([-o(p,j,d),-o(p,v,q)],format!("against (P := p{p}) (tip{i}.next_occurs t e{j}{u} e{u}{v} ne{i} gap{i} fix{u}{j}) {}",forbidden(k)));
                }
            }
            f.add([e(j, v, fixed)], format!("unitEq next{i}"));
            f.add([e(j, t.marker(u, v), signs[i])], format!("unitEq nm{i}"));
        }
        for (k, &(i, j)) in t.edges.iter().enumerate() {
            let w = m + k;
            for z in [i, j] {
                let up = signs[z] == 2;
                let mark = format!("sep{w}.{}", if up { "left" } else { "right" });
                let win = if up {
                    format!("w{w}")
                } else {
                    format!("(w{w}.flip k)")
                };
                f.add([e(z, w, signs[z])], format!("unitEq {mark}"));
                if t.tips.contains(&(i, j)) || t.tips.contains(&(j, i)) {
                    let args = if up {
                        format!(".1 s{z} k (a := 7 - b) rfl")
                    } else {
                        format!(".2 s{z} (br k) (bd k).symm")
                    };
                    f.add(
                        [-e(p, w, -signs[z]), -o(p, z, signs[z])],
                        format!("forceBlue st{w}{args} p{p}"),
                    );
                }
                for &a in &t.comp[z] {
                    for d in R {
                        f.add(
                            [-e(p, w, d), -o(p, a, d)],
                            format!("noMark t s{z} g{z} {win} {mark} c{z}_{a} {} p{p}", red(d)),
                        );
                    }
                }
            }
        }
        for q in 0..width {
            f.domain(width, p, q);
            if let Some(&s) = signs.get(q) {
                for d in [1, -1, s] {
                    f.add(
                        [-e(p, q, d), o(p, q, d)],
                        format!("fromFirst p{p} g{q} {}", label(d)),
                    );
                }
                let (end, mark) = if s == 2 {
                    ("endMark", "markUp")
                } else {
                    ("endBack", "markDown")
                };
                f.add([-e(p, q, -s)], format!("{end} k p{p} h{q}"));
                if let Some(&d) = t.fixed.get(&(p, q)) {
                    f.add(
                        [e(p, q, d)],
                        format!("unitEq (TwoTrees.carry fix{p}{q} g{p} g{q})"),
                    );
                }
                for w in m..width {
                    for d in R {
                        f.add(
                            [-e(p, w, d), -e(p, q, d), e(q, w, -s)],
                            format!("{mark} k {} p{p} w{w} h{q}", red(d)),
                        );
                    }
                }
            }
            f.triangles(width, p, q);
        }
    }
    // Requested comparisons are already joints. All other comparisons
    // must discharge an additional premise fixing the ordered label.
    let mut matching = |p, q, d, guard: bool| {
        let term = if guard {
            "(orderedJoint j)".to_string()
        } else {
            format!("j{p}_{q}")
        };
        let prefix = if guard {
            format!("fun j : first M p{p} p{q} = {} ↦ ", label(d))
        } else {
            String::new()
        };
        let lits = if guard { vec![-e(p, q, d)] } else { vec![] };
        if !guard {
            for z in 0..width {
                for (k, (a, s, b)) in BAD.into_iter().enumerate() {
                    if a == d {
                        f.add(
                            [-e(q, z, s), -e(p, z, b)],
                            format!("Rules.left {} ({term}.after p{z})", forbidden(k)),
                        );
                    }
                }
            }
        }
        if R.contains(&d) {
            let back = format!("(back {} {} {} {term})", red(d), diff(d), red(-d));
            for (i, &s) in signs.iter().enumerate() {
                for (x, y, a, g) in [(p, q, d, &term), (q, p, -d, &back)] {
                    let mut row = lits.clone();
                    row.extend([-o(x, i, a), o(y, i, s)]);
                    f.add(row, format!("{prefix}need {} s{i} {g}", red(a)));
                    let mut row = lits.clone();
                    row.extend([-o(x, i, -a), o(y, i, s), o(y, i, a)]);
                    f.add(
                        row,
                        format!("{prefix}either {} {} s{i} {g}", red(a), red(-a)),
                    );
                }
            }
        }
    };
    for (k, &(i, j, d, b)) in t.demands.iter().enumerate() {
        matching(i, width + k, d, false);
        matching(j, width + k, b, false);
    }
    for p in 0..rows {
        for q in 0..width {
            for d in R {
                matching(p, q, d, true);
            }
        }
    }
    if t.isolated {
        order::isolated(&mut f, out, m / 2, rows);
    }
    f
}
