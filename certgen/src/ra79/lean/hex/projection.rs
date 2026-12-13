//! Project allowed ordinary profiles onto their first five coordinates,
//! then eliminate all labelled comparisons by missing triangle witnesses.
use super::*;
use std::collections::BTreeSet;

type Row = Vec<Vec<i32>>;
fn allowed(x: &Row) -> bool {
    if x[6].iter().any(|d| R.contains(d)) && x[7].iter().any(|d| R.contains(d)) {
        return false;
    }
    for b in [2, -2] {
        for d in R {
            if !(0..8).any(|i| SIDE[i] == b && x[i].contains(&d)) {
                return false;
            }
        }
    }
    for i in 0..3 {
        for j in 3..6 {
            if R.contains(&T[i][j])
                && x[i].contains(&2)
                && x[j].contains(&-2)
                && !R.iter().any(|d| {
                    (0..8).all(|k| {
                        !x[k].contains(d) || R.contains(&T[k][if SIDE[k] == 2 { i } else { j }])
                    })
                })
            {
                return false;
            }
        }
    }
    true
}

pub(super) fn rows() -> Result<Vec<Row>> {
    let mut rows: Vec<Row> = vec![vec![]];
    for (i, b) in SIDE.into_iter().enumerate() {
        let mut next = vec![];
        for x in rows {
            for s in [
                vec![1],
                vec![-1],
                vec![b],
                vec![1, -1],
                vec![1, b],
                vec![-1, b],
                vec![1, -1, b],
            ] {
                if (0..i.min(6)).all(|j| {
                    s.iter().all(|&d| {
                        x[j].iter().all(|&r| {
                            !BAD.contains(&(d, T[i][j], r))
                                && (i >= 6 || !BAD.contains(&(r, T[j][i], d)))
                        })
                    })
                }) {
                    let mut row = x.clone();
                    row.push(s);
                    next.push(row);
                }
            }
        }
        rows = next;
    }
    let types: BTreeSet<_> = rows
        .into_iter()
        .filter(allowed)
        .map(|mut x| {
            x.truncate(5);
            x
        })
        .collect();
    ensure!(
        types.len() == 18,
        "unexpected number of projected hexagon profiles"
    );
    Ok(types.into_iter().collect())
}

// Search the small projection directly. At a conflict learn the negation
// of the current decision path, in postorder, for reverse unit propagation.
fn visit(clauses: &[Vec<i32>], decisions: &mut Vec<i32>, trace: &mut Clauses) -> Result<()> {
    let mut known: HashSet<_> = decisions.iter().copied().collect();
    'propagate: loop {
        let mut first = None;
        for row in clauses {
            if row.iter().any(|x| known.contains(x)) {
                continue;
            }
            let mut free = row.iter().copied().filter(|v| !known.contains(&-v));
            let Some(v) = free.next() else {
                break 'propagate;
            };
            if free.next().is_none() {
                known.insert(v);
                continue 'propagate;
            }
            first.get_or_insert(v);
        }
        let v = first.context("surviving projection")?;
        for d in [v, -v] {
            decisions.push(d);
            visit(clauses, decisions, trace)?;
            decisions.pop();
        }
        break;
    }
    if !decisions.is_empty() {
        trace.push(decisions.iter().map(|x| -x).collect());
    }
    Ok(())
}
fn code(d: i32) -> usize {
    A.iter().position(|&a| a == d).unwrap()
}
fn missed(i: usize) -> &'static str {
    if SIDE[i] == 2 {
        "⟨fun _ ↦ k, fun h ↦ (neqB k h).elim⟩"
    } else {
        "⟨fun h ↦ (neqB k h.symm).elim, fun _ ↦ br k⟩"
    }
}

pub(super) fn certify(rows: &[Row]) -> Result<String> {
    let mut roots = vec![];
    let mut terms = vec![];
    let mut add = |term: String, row: Vec<i32>| {
        roots.push(row);
        terms.push(term);
    };
    let e = |i: usize, s| (1 + 4 * i + code(s)) as i32;
    for (i, b) in SIDE.into_iter().enumerate() {
        add(format!("wrong{} k F x {i} rfl", end(b)), vec![-e(i, -b)]);
        add(
            format!("t.nonemptyClause r x {i}"),
            vec![e(i, 1), e(i, -1), e(i, b)],
        );
    }
    for b in [2, -2] {
        for s in R {
            add(
                format!("signed{} k cover x {} {}", end(b), label(s), red(s)),
                (0..8).filter(|&i| SIDE[i] == b).map(|i| e(i, s)).collect(),
            );
        }
    }
    for s in R {
        for t in R {
            add(
                format!("noExternalClause separateExt x {} {}", red(s), red(t)),
                vec![-e(6, s), -e(7, t)],
            );
        }
    }
    for (i, row) in T.iter().enumerate() {
        for (j, &d) in row.iter().enumerate() {
            if i == j {
                continue;
            }
            for (s, v, t) in BAD {
                if v == d && (R.contains(&s) || s == SIDE[i]) && (R.contains(&t) || t == SIDE[j]) {
                    add(
                        format!(
                            "orderedClause table x {i} {j} {} {} {}",
                            label(s),
                            label(t),
                            forbidden(s, v, t)
                        ),
                        vec![-e(i, s), -e(j, t)],
                    );
                }
            }
        }
    }
    for i in 0..3 {
        for j in 3..6 {
            if !R.contains(&T[i][j]) {
                continue;
            }
            let misses = (0..8).filter(|&a| !R.contains(&T[a][if SIDE[a] == 2 { i } else { j }]));
            for a in misses.clone() {
                for z in misses.clone() {
                    add(
                        format!(
                            "separatorClause k r table x {i} {j} {a} {z} rfl rfl {} {} {}",
                            red(T[i][j]),
                            missed(a),
                            missed(z)
                        ),
                        vec![-e(i, 2), -e(j, -2), -e(a, 1), -e(z, -1)],
                    );
                }
            }
        }
    }
    for (t, row) in rows.iter().enumerate() {
        add(
            format!("denyRow denied {t}"),
            (0..5)
                .flat_map(|i| {
                    A.map(|s| {
                        if row[i].contains(&s) {
                            -e(i, s)
                        } else {
                            e(i, s)
                        }
                    })
                })
                .collect(),
        );
    }
    let mut trace = vec![];
    visit(&roots, &mut vec![], &mut trace)?;
    let (used, lines) = rup::trim(&roots, &trace)?;
    let mut out = ALLOWED.to_owned();
    out += &close(
        &used.iter().map(|&i| terms[i].clone()).collect::<Vec<_>>(),
        &lines,
    );
    Ok(out + "\nend RACatalog.S0N2.RA79.PairSamples.Hexagon.Frame\n")
}

fn unmatched(x: &Row, d: i32, y: &Row) -> Option<(&'static str, usize, usize)> {
    for (i, (s, t)) in x.iter().zip(y).enumerate() {
        for &a in s {
            if t.iter().all(|&b| BAD.contains(&(d, b, a))) {
                return Some(("Left", i, code(a)));
            }
        }
        for &b in t {
            if s.iter().all(|&a| BAD.contains(&(d, b, a))) {
                return Some(("Right", i, code(b)));
            }
        }
    }
    None
}

pub(super) fn elimination(rows: &[Row]) -> Result<String> {
    let mut out = DELETION.to_owned();
    let mut live = BTreeSet::new();
    for (x, s) in rows.iter().enumerate() {
        for (d, label) in A.into_iter().enumerate() {
            for (y, t) in rows.iter().enumerate() {
                if let Some((side, i, a)) = unmatched(s, label, t) {
                    writeln!(out,"  have n{x}_{d}_{y} := h.reject{side} {x} {d} {y} {i} {a} (by decide) (by decide)")?;
                } else {
                    live.insert((x, d, y));
                }
            }
        }
    }
    while !live.is_empty() {
        let mut remove = vec![];
        for &(x, d, y) in &live {
            'demand: for (b, &db) in A.iter().enumerate() {
                for (a, &da) in A.iter().enumerate() {
                    if !BAD.contains(&(A[d], db, da))
                        && !(0..18).any(|z| live.contains(&(x, a, z)) && live.contains(&(y, b, z)))
                    {
                        remove.push(((x, d, y), a, b));
                        break 'demand;
                    }
                }
            }
        }
        ensure!(!remove.is_empty(), "surviving hexagon comparisons");
        writeln!(
            out,
            "  -- {} comparisons remain. Eliminate {} by missing witnesses.",
            live.len(),
            remove.len()
        )?;
        for &((x, d, y), a, b) in &remove {
            writeln!(
                out,
                "  have n{x}_{d}_{y} := h.rejectDemand {x} {d} {y} {a} {b} (by decide) (all18"
            )?;
            let terms: Vec<_> = (0..18)
                .map(|z| {
                    if live.contains(&(x, a, z)) {
                        format!("(.inr n{y}_{b}_{z})")
                    } else {
                        format!("(.inl n{x}_{a}_{z})")
                    }
                })
                .collect();
            out += &terms
                .chunks(5)
                .map(|g| format!("    {}", g.join(" ")))
                .collect::<Vec<_>>()
                .join("\n");
            out += ")\n";
        }
        for (id, _, _) in remove {
            live.remove(&id);
        }
    }
    out += "  exact all18\n";
    for x in 0..18 {
        out += "    (all4\n";
        for d in 0..4 {
            let terms: Vec<_> = (0..18).map(|y| format!("n{x}_{d}_{y}")).collect();
            writeln!(
                out,
                "      (all18 {}\n        {}){}",
                terms[..9].join(" "),
                terms[9..].join(" "),
                if d == 3 { ")" } else { "" }
            )?;
        }
    }
    Ok(out + "\nend RACatalog.S0N2.RA79.PairSamples.Hexagon\n")
}

const ALLOWED: &str = "/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonAllowedRules
meta import Solution.Theory.RA79.ClauseProof

/-!
# The eighteen projected ordinary profiles

Generated by `certgen ra79`. Assuming that
every projected row fails, derive a contradiction by unit propagation.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon.Frame
open Filter Deletion Rules

set_option linter.style.longLine false in
theorem allowed {X : Type*} {M : code.Rep X} {b d : ℕ} {F : Frame M b d}
    (k : Blue b) (r : Red d) (t : F.Normal)
    (cover : ∀ U, AtEnd M b U ∨ AtEnd M (7 - b) U → ∃ i, U ∈ F.cell i)
    (table : ∀ i (j : Fin 6) P Q, P ∈ F.cell i → Q ∈ F.cell (Fin.castLE (by decide) j) →
      first M P Q = value b d i j)
    (separateExt : ∀ (x : X) P Q, P ∈ F.cell 6 → Q ∈ F.cell 7 →
      Red (first M (pure x) P) → Red (first M (pure x) Q) → False)
    (x : X) : ∃ t : Fin 18, ∀ i : Fin 5, ∀ a : Fin 4,
      F.Has x (Fin.castLE (by decide) i) (label b d a) ↔ profile t i a := by
  by_contra denied
";

const DELETION: &str = "/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonClosure

/-!
# Deletion certificate for the eighteen projected rows

Generated by `certgen ra79`. Each demand
uses earlier exclusions on one of its two legs for each possible witness.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon

set_option maxHeartbeats 0 in
-- The certificate proves one exclusion for each of 1296 labelled comparisons.
set_option maxRecDepth 100000 in
theorem emptyProfiles {E : Fin 18 → Fin 4 → Fin 18 → Prop} (h : Viable profile E) :
    ∀ i d j, ¬ E i d j := by
";
