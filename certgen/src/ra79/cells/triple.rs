//! Three isolated cells. Begin with the four target comparisons of an
//! ordinary point. Subsequent requests refer to previously obtained legs.
use super::*;

const REQUESTS: [(usize, i32, i32); 14] = [
    (0, -1, 1),
    (3, 1, -1),
    (2, -1, 1),
    (0, 2, 1),
    (10, -1, 1),
    (10, -1, -1),
    (11, -1, 1),
    (10, 2, -1),
    (12, 1, -1),
    (10, 1, 1),
    (18, 1, -1),
    (18, -1, 1),
    (13, -1, 1),
    (18, 1, 1),
];
const ROWS: usize = 38 + REQUESTS.len();
type Leg = (usize, usize, i32, String);
fn e(p: usize, q: usize, d: i32) -> i32 {
    lit(9, p, q, d)
}
fn support(x: usize, j: usize, d: i32) -> i32 {
    (3000 + 12 * x + 2 * j + code(d)) as i32
}
fn side(i: usize) -> i32 {
    if i.is_multiple_of(2) {
        2
    } else {
        -2
    }
}
fn end(i: usize) -> &'static str {
    if i.is_multiple_of(2) {
        "high"
    } else {
        "low"
    }
}

fn joint(f: &mut Formula, x: usize, y: usize, d: i32, name: &str) {
    for (k, (a, b, c)) in BAD.into_iter().enumerate() {
        if a == d {
            for z in 0..9 {
                f.add(
                    [-e(y, z, b), -e(x, z, c)],
                    format!("Rules.left {} ({name}.after p{z})", forbidden(k)),
                );
            }
        }
        if b == d && x < 9 && y < 9 {
            for z in 0..ROWS {
                f.add(
                    [-e(z, x, a), -e(z, y, c)],
                    format!("Rules.mid {} ({name}.before p{z})", forbidden(k)),
                );
            }
        }
    }
    if R.contains(&d) {
        for i in 0..6 {
            let m = i / 2;
            let lemma = format!(
                "c{m}.isolated.joint_{} k g{m}.high g{m}.low g{m}.sep",
                end(i)
            );
            f.add(
                [-support(x, i, d), -e(y, 6 + m, -side(i))],
                format!("{lemma} {} {name}", red(d)),
            );
            f.add(
                [-support(y, i, -d), -e(x, 6 + m, -side(i))],
                format!("{lemma} {} ({name}.revRed {})", red(-d), red(d)),
            );
        }
    }
}

fn ask(f: &mut Formula, out: &mut String, z: usize, leg: &Leg, a: i32, b: i32) -> [Leg; 2] {
    let (x, y, d, name) = leg;
    *out += &format!(
        "  obtain ⟨p{z},u{z},v{z}⟩ := demand k {} {} {} {name} (by decide)\n",
        code(*d),
        code(a),
        code(b)
    );
    let legs = [(*x, z, a, format!("u{z}")), (*y, z, b, format!("v{z}"))];
    for (p, q, s, t) in &legs {
        joint(f, *p, *q, *s, t);
    }
    legs
}

pub(super) fn build() -> (String, String, Formula) {
    let mut out = header(
        "IsolatedThreeRules",
        "Three isolated cells are impossible",
        BASE,
        " CrossingGraph",
    );
    out += "theorem CrossingGraph.Cell.noTriple {X : Type*} [Nonempty X] {M : code.Rep X} {b : ℕ}
    (k : Blue b) (supplied : Cell.Supplied M b) (T : Cell.Triple M b) : False := by
  have r : Red 1 := .inl rfl\n";
    let mut f = Formula::default();
    for i in 0..3 {
        let (u, v, w) = (2 * i, 2 * i + 1, 6 + i);
        out += &format!(
            "  let c{i} := T.c {i}
  let g{i} := c{i}.pick k
  let p{u} := g{i}.H
  let p{v} := g{i}.L
  let p{w} := g{i}.W
  have h{u} := g{i}.high.1
  have h{v} := g{i}.low.1
  have a{w} := g{i}.sep.arch k\n"
        );
        f.add([e(u, w, 2)], format!("unitEq g{i}.sep.left"));
        f.add([e(v, w, -2)], format!("unitEq g{i}.sep.right"));
        f.add(
            [-e(u, v, -2)],
            format!("denyOfRed (g{i}.sep.hits k).1 (br k)"),
        );
        f.add([-e(v, u, 2)], format!("denyOfRed (g{i}.sep.hits k).2 k"));
    }
    for i in 0..3 {
        for j in 0..3 {
            if i == j {
                continue;
            }
            let (u, v) = (2 * i, 2 * j + 1);
            out+=&format!("  have n{i}{j} : c{i} ≠ c{j} := T.c.injective.ne (by decide : ({i} : Fin 3) ≠ {j})\n");
            f.add(
                [e(u, j + 6, -2), e(u + 1, j + 6, 2)],
                format!("applyOr (g{i}.one_blue g{j} k n{i}{j})"),
            );
            for b in [2, -2] {
                f.add(
                    [-e(6 + i, 6 + j, b), -e(6 + j, 6 + i, b)],
                    format!("g{i}.no_equal_blue g{j} k n{i}{j} {}", blue(b)),
                );
            }
            out+=&format!("  have m{i}{j} : ¬ JointRed M p{u} p{v} := fun h ↦ Cell.apart n{i}{j} ⟨_,g{i}.high,_,g{j}.low,h⟩\n");
            f.add(
                [e(u, v, -2)],
                format!("unitEq (PathTests.missing h{v} m{i}{j})"),
            );
            f.add(
                [e(v, u, 2)],
                format!("unitEq (PathTests.missing h{u} (fun u ↦ m{i}{j} u.symm))"),
            );
        }
    }
    for x in 0..ROWS {
        for j in 0..9 {
            f.domain(9, x, j);
            if j < 6 {
                let tag = if side(j) == 2 { "endMark" } else { "endBack" };
                f.add([-e(x, j, -side(j))], format!("{tag} k p{x} h{j}"));
            }
            if x == j {
                f.add(
                    [e(x, j, 2), e(x, j, -2)],
                    format!("Rules.diagonal k M f{j}"),
                );
            }
        }
    }
    for j in 0..6 {
        out += &format!("  have f{j} := h{j}.escapes {}\n", blue(side(j)));
    }
    for i in 0..3 {
        let w = 6 + i;
        out += &format!("  have f{w} := a{w}.free k\n  have w{w} := a{w}.window k\n");
        joint(&mut f, 2 * i, w, 2, &format!("a{w}.hw"));
        joint(&mut f, w, 2 * i + 1, 2, &format!("a{w}.wl"));
        for x in 0..ROWS {
            for j in 0..6 {
                for d in R {
                    let tag = if side(j) == 2 { "markUp" } else { "markDown" };
                    f.add(
                        [-e(x, w, d), -e(x, j, d), e(j, w, -side(j))],
                        format!("{tag} k {} p{x} w{w} h{j}", red(d)),
                    );
                }
            }
        }
    }
    for x in 0..ROWS {
        for i in 0..9 {
            f.triangles(9, x, i);
        }
    }
    let mut z = 9;
    for x in 0..6 {
        let w = 6 + x / 2;
        let leg = if x % 2 == 0 {
            format!("a{w}.hw")
        } else {
            format!("(a{w}.wl.revBlue k)")
        };
        let edge = (x, w, side(x), leg);
        for a in R {
            for b in R {
                ask(&mut f, &mut out, z, &edge, a, b);
                z += 1;
            }
        }
    }
    out += "  let p33 : Ultrafilter X := pure T.x\n";
    for i in 0..3 {
        f.add(
            [-support(33, 2 * i, 1), -support(33, 2 * i, -1)],
            format!("T.split {i}"),
        );
    }
    let mut members: Vec<_> = (0..6)
        .map(|i| (i, i, format!("g{}.{}", i / 2, end(i))))
        .collect();
    let mut edges = vec![];
    for (y, i, d, t) in [
        (34, 0, 1, "U"),
        (35, 2, -1, "V"),
        (36, 5, 1, "Y"),
        (37, 5, -1, "Z"),
    ] {
        let lower = t.to_lowercase();
        out += &format!("  let p{y} := T.{t}\n  have j{y} := orderedJoint T.{lower}\n");
        joint(&mut f, 33, y, d, &format!("j{y}"));
        edges.push((33, y, d, format!("j{y}")));
        members.push((y, i, format!("T.h{t}")));
        f.add(
            [support(33, i, d)],
            format!("applyUnit (Supports.of_hit T.h{t} T.{lower})"),
        );
        let tag = if side(i) == 2 { "markUp" } else { "markDown" };
        for w in 6..9 {
            f.add(
                [-e(33, w, d), e(y, w, -side(i))],
                format!("({tag} k {} p33 w{w} T.h{t}.1 · T.{lower})", red(d)),
            );
        }
    }
    for (k, (index, a, b)) in REQUESTS.into_iter().enumerate() {
        edges.extend(ask(&mut f, &mut out, 38 + k, &edges[index], a, b));
    }
    for (x, i, t) in members {
        let m = i / 2;
        for j in 0..3 {
            let eq = format!("(g{j}.{}_unique k {t})", end(i));
            if j == m {
                f.add([e(x, 6 + j, side(i))], format!("unitEq ({eq}.mpr rfl)"));
            } else {
                f.add([-e(x, 6 + j, side(i))], format!("mt {eq}.mp n{m}{j}"));
            }
        }
        for d in R {
            f.add(
                [support(x, i ^ 1, d)],
                format!(
                    "applyUnit (c{m}.isolated.support_{} k {t} {})",
                    end(i ^ 1),
                    red(d)
                ),
            );
        }
    }
    for x in 0..ROWS {
        for d in R {
            for offset in 0..2 {
                f.add(
                    [0, 2, 4].map(|i| support(x, i + offset, d)),
                    format!("T.{} supplied p{x} {}", end(offset), red(d)),
                );
            }
        }
        for i in 0..6 {
            let (m, b, tag) = (i / 2, side(i), end(i));
            let args = format!("k g{m}.high g{m}.low g{m}.sep");
            let lemma = format!("c{m}.isolated");
            for d in R {
                let t = support(x, i, d);
                f.add(
                    [-e(x, i, d), t],
                    format!("supportsHit p{x} g{m}.{tag} {}", red(d)),
                );
                let prem = format!("({lemma}.supported_{tag} {args} {})", red(d));
                f.add([-t, -e(x, 6 + m, b)], format!("supportedMark p{x} {prem}"));
                f.add([-t, -e(x, 6 + m, d)], format!("supportedSign p{x} {prem}"));
                if b == 2 {
                    for s in R {
                        f.add(
                            [-t, -support(x, i + 1, s)],
                            format!("{lemma}.incompatible (P := p{x}) k {} {}", red(d), red(s)),
                        );
                    }
                }
                for j in 0..9 {
                    let rule = format!("{lemma}.joint_{tag} {args}");
                    f.add(
                        [-e(x, j, d), -t, -e(j, 6 + m, -b)],
                        format!("jointBlock p{x} p{j} {} ({rule} {})", red(d), red(d)),
                    );
                    f.add(
                        [-e(x, j, d), -support(j, i, -d), -e(x, 6 + m, -b)],
                        format!("jointBlockRev p{x} p{j} {} ({rule} {})", red(d), red(-d)),
                    );
                }
            }
        }
    }
    ("IsolatedThree".into(), out, f)
}
