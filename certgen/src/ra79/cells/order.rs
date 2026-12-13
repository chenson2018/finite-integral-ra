//! Symmetry breaking via the lexicographic order of records relative to cell 0.
use super::*;

fn record(
    width: usize,
    m: usize,
    i: usize,
    (flags, x, y): (i32, i32, i32),
    prefix: char,
) -> (String, String, Vec<i32>) {
    let (h, l) = (2 * i, 2 * i + 1);
    let mut signs = if flags & 1 != 0 {
        vec![(h, m, -2), (h, 0, x)]
    } else {
        vec![(h, m, x)]
    };
    if flags & 2 != 0 {
        signs.extend([(l, m, 2), (l, 1, y)]);
    } else {
        signs.push((l, m, y));
    }
    let mut lemma = match flags {
        1 => format!("tag1 k (E 0) (E {i}) {}", red(y)),
        2 => format!("tag2 k (E 0) (E {i}) {}", red(x)),
        _ => format!("tag3 (E 0) (E {i})"),
    };
    let mut binders = vec![];
    let mut row = vec![];
    for (j, (p, q, d)) in signs.into_iter().enumerate() {
        let label = ["1", "2", "b", "7 - b"][code(d)];
        binders.push(format!("({prefix}{j} : first M p{p} p{q} = {label})"));
        lemma += &format!(" {prefix}{j}");
        row.push(-lit(width, p, q, d));
    }
    (binders.join(" "), format!("({lemma})"), row)
}

fn sorted(f: &mut Formula, out: &mut String, n: usize, i: usize, j: usize) {
    *out += &format!("  have ord{i}{j} := sorted {i} {j} (by decide) (by decide)\n");
    let tags = (1..=3).flat_map(|k| R.into_iter().flat_map(move |x| R.map(|y| (k, x, y))));
    for left in tags.clone() {
        let (bs, s, u) = record(3 * n, 2 * n, i, left, 'x');
        for right in tags.clone().filter(|&r| r <= left) {
            let (bt, t, v) = record(3 * n, 2 * n, j, right, 'y');
            let mut row = u.clone();
            row.extend(v);
            f.add(
                row,
                format!("(fun {bs} {bt} ↦ wrongOrder ord{i}{j} {s} {t} (by decide))"),
            );
        }
    }
}

fn apart(f: &mut Formula, n: usize, i: usize, j: usize) {
    let e = |p, q, d| lit(3 * n, p, q, d);
    let (p, q, w) = (2 * i, 2 * i + 1, 2 * n + j);
    let sep = format!("(apart {i} {j} (by decide))");
    f.add([e(p, w, -2), e(q, w, 2)], format!("{sep}.marks k"));
    f.add([-e(p, w, 2)], format!("{sep}.high k"));
    f.add([-e(q, w, -2)], format!("{sep}.low k"));
    f.add(
        [-e(p, w, -2), -e(p, 2 * j, 2)],
        format!("noHighBlue k (E {i}) (E {j})"),
    );
    f.add(
        [-e(q, w, 2), -e(q, 2 * j + 1, -2)],
        format!("noLowBlue k (E {i}) (E {j})"),
    );
}

pub(super) fn isolated(f: &mut Formula, out: &mut String, n: usize, rows: usize) {
    let e = |p, q, d| lit(3 * n, p, q, d);
    for i in 0..n {
        let w = 2 * n + i;
        f.add(
            [e(w, w, 2), e(w, w, -2)],
            format!("Rules.diagonal k M f{w}"),
        );
        for d in R {
            f.add(
                [e(rows + 2 * i, 2 * i + 1, d)],
                format!("applyUnit (oh {i} _ {})", red(d)),
            );
            f.add(
                [e(rows + 2 * i + 1, 2 * i, d)],
                format!("applyUnit (ol {i} _ {})", red(d)),
            );
        }
        for j in 0..n {
            if i != j {
                apart(f, n, i, j);
            }
        }
    }
    for i in 1..n - 1 {
        sorted(f, out, n, i, i + 1);
    }
}

pub(super) fn six(data: Certificate) -> Result<Modules> {
    let mut out = header(
        "ParallelSixRules",
        "Excluding seven pairs in record order",
        BASE,
        " ParallelSix",
    );
    out += "theorem ParallelSix.conflict {X : Type*} {M : code.Rep X} {b : ℕ}
    (k : Blue b) (E : Fin 7 → Edge M b) (apart : ∀ i j, i ≠ j → Apart (E i) (E j))
    (sorted : ∀ i j, 0 < i → i < j → key (E 0) (E i) < key (E 0) (E j)) : False := by
  have r : Red 1 := Or.inl rfl\n";
    let mut f = Formula::default();
    let e = |p, q, d| lit(21, p, q, d);
    for p in 0..21 {
        for q in 0..21 {
            f.domain(21, p, q);
            if q < 14 {
                let (rule, b) = if q % 2 == 0 {
                    ("endMark", 2)
                } else {
                    ("endBack", -2)
                };
                f.add([-e(p, q, -b)], format!("{rule} k p{p} h{q}"));
            }
            f.triangles(21, p, q);
        }
    }
    for i in 0..7 {
        let (h, l, w) = (2 * i, 2 * i + 1, 14 + i);
        out += &format!(
            "  let p{h} := (E {i}).H
  let p{l} := (E {i}).L
  let p{w} := (E {i}).W
  have h{h} := (E {i}).sep.hi
  have h{l} := (E {i}).sep.lo
  have f{h} := h{h}.escapes k
  have f{l} := h{l}.escapes (br k)
  have f{w} := (E {i}).sep.free\n"
        );
        f.add([e(h, w, 2)], format!("unitEq (E {i}).sep.left"));
        f.add([e(l, w, -2)], format!("unitEq (E {i}).sep.right"));
        for j in 0..7 {
            if i != j {
                apart(&mut f, 7, j, i);
            }
        }
    }
    for i in 1..7 {
        for j in i + 1..7 {
            sorted(&mut f, &mut out, 7, i, j);
        }
    }
    out += &f.close(data)?;
    writeln!(out, "\nend {BASE}")?;
    Ok(vec![("ParallelSixConflict".into(), out)])
}
