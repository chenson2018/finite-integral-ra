//! Directed paths, cycles, and the six-cycle classification.
use super::*;

pub(crate) const SIDE: [i32; 8] = [2, 2, 2, -2, -2, -2, 2, -2];
const fn table_labels(rows: [&[u8; 6]; 6]) -> [[i32; 6]; 8] {
    let mut t = [[0; 6]; 8];
    let mut i = 0;
    while i < 8 {
        let row = match i {
            6 => b"+<->>>",
            7 => b"<<<-+>",
            _ => rows[i],
        };
        let mut j = 0;
        while j < 6 {
            t[i][j] = match row[j] {
                b'+' => 1,
                b'-' => -1,
                b'<' => 2,
                b'>' => -2,
                _ => panic!("bad table label"),
            };
            j += 1;
        }
        i += 1;
    }
    t
}
pub(crate) const TABLES: [[[i32; 6]; 8]; 2] = [
    table_labels([
        b"<-++>-", b"<<<-+>", b"<+<>-+", b"-+<>>+", b"<-++>-", b"+<->>>",
    ]),
    table_labels([
        b"<-<+>-", b"<<<-+>", b"-+<>-+", b"-+<>-+", b"<-+>>-", b"+<->>>",
    ]),
];

fn separation(s: &mut Sample, h: usize, l: usize, d: i32) {
    let w = s.side.len();
    s.side.push(0);
    s.returns.push((h, l, w, d));
    s.red(h, w);
    s.red(l, w);
}

pub(super) fn directed(size: usize, out: Option<Emit>) -> Sample {
    let mut s = Sample::default();
    s.side.extend((0..size).map(|i| 2 * R[i % 2]));
    s.overlap = size == 11;
    for i in 0..size.min(10) {
        let j = (i + 1) % size;
        let (h, l) = if i % 2 == 0 { (i, j) } else { (j, i) };
        let w = s.side.len();
        separation(&mut s, h, l, R[i % 2]);
        s.facts.extend([(h, w, 2), (l, w, -2)]);
        if size == 8 {
            s.facts.extend([(i, j, 1), (j, i, -1)]);
        }
    }
    if size == 8 {
        for i in (0..8usize).step_by(2) {
            for j in (1..8).step_by(2) {
                if !matches!(i.abs_diff(j), 1 | 7) {
                    s.facts.extend([(i, j, -2), (j, i, 2)]);
                }
            }
        }
    } else {
        for i in 0..size {
            for j in 0..size {
                if i % 2 != j % 2 {
                    let d = match (j + size - i) % size {
                        1 => 1,
                        delta if delta == size - 1 => -1,
                        _ => s.side[j],
                    };
                    s.facts.push((i, j, d));
                }
            }
        }
    }
    if size == 10 {
        s.side.extend([2, -2, 2, -2]);
        s.extra = 1;
    }
    let Some(f) = out else { return s };
    let g = s.sample(f);
    g.facts(&s.facts, f);
    if size == 10 {
        let e = edge(g.n);
        let x = g.rows - 1;
        g.facts(&[(x, 20, 1), (x, 21, 1), (x, 22, -1), (x, 23, -1)], f);
        g.reciprocal(f);
        f(&[-e(0, 8, 1), e(0, 2, -1)]);
        // The five forbidden conjunctions in the pentagon argument.
        for i in 0..5 {
            f(&pentagon(i).map(|(j, d)| -e(x, j, d)));
        }
    }
    s
}

pub(crate) fn pentagon(i: usize) -> [(usize, i32); 6] {
    let high = |i: usize| 2 * i % 10;
    let lower = |i| 10 + high(i);
    let upper = |i| 10 + (high(i) + 9) % 10;
    [
        (high(i + 1), -1),
        (high(i + 2), 1),
        (lower(i), 2),
        (upper(i), 2),
        (lower(i + 1), -2),
        (upper(i + 2), -2),
    ]
}

pub(super) fn hexagon(name: &str, stage: usize, out: Option<Emit>) -> Sample {
    let mut s = Sample::new(&SIDE[..6], &[], &[]);
    for h in 0..3 {
        for l in [3 + h, 3 + (h + 2) % 3] {
            separation(&mut s, h, l, 0);
        }
    }
    // Fixed ordinary point choices. Coordinate 0 means x and 1 means y.
    let mut fixed = vec![];
    if name == "hexagon" {
        for k in 1..12 {
            s.child(k / 2, R[k % 2]);
        }
    } else {
        let options: &[(usize, i32, i32)] = match (name, stage) {
            ("hexextra", _) => &[(0, -2, 1), (0, -2, -1), (1, 2, 1), (1, 2, -1)],
            (_, 0) => &[(0, 2, 1), (0, 2, -1), (0, -2, 1), (0, -2, -1)],
            (_, 1) => &[(0, 2, -1), (0, -2, 1)],
            _ => &[
                (0, 2, -1),
                (0, -2, 1),
                (0, -2, -1),
                (1, 2, 1),
                (1, -2, 1),
                (1, -2, -1),
            ],
        };
        for &(p, b, d) in options {
            fixed.push((p, s.side.len(), d));
            s.side.extend([b, 0]);
        }
        if name == "nohex" && stage >= 2 {
            for &(_, i, _) in &fixed {
                for d in R {
                    s.child(i, d);
                }
            }
        }
        s.extra = if name == "hexextra" || stage >= 2 {
            2
        } else {
            1
        };
    }
    let Some(f) = out else { return s };
    let g = s.sample(f);
    let e = edge(g.n);
    let x = g.n + s.witnesses.len();
    let y = x + 1;
    g.reciprocal(f);
    for &(i, j, _) in &s.children {
        f(&[-e(i, j, s.side[j])]);
    }
    let ring = &s.returns[..6];
    let mut directed = vec![];
    for (k, &(h, l, w, _)) in ring.iter().enumerate() {
        let d = R[k % 2];
        if name == "hexagon" {
            directed.extend([-e(h, l, d), -e(l, h, -d)]);
        } else {
            g.facts(&[(h, l, d), (l, h, -d)], f);
        }
        if name != "hexextra" {
            g.facts(&[(h, w, 2), (l, w, -2)], f);
        }
    }
    if name == "hexextra" {
        for &(h, l, w, _) in ring {
            g.facts(&[(h, w, 2), (l, w, -2)], f);
            f(&[-e(h, l, -2)]);
        }
    }
    for i in 0..3 {
        f(&[e(i, 3 + (i + 1) % 3, -2)]);
    }
    if name == "hexagon" {
        for &(i, j, _, _) in ring {
            f(&[-e(i, j, -2)]);
        }
        f(&[e(0, 3, 1)]);
        f(&directed);
        return s;
    }
    for (p, j, d) in fixed {
        let w = j + 1;
        let b = -s.side[j];
        g.facts(&[(x + p, j, d), (x + p, w, b)], f);
        g.grouped_joint(w, j, b, f);
        g.marks(w, &s.children, f);
        if name == "hexextra" {
            f(&(0..6)
                .filter(|&k| s.side[k] == b)
                .map(|k| -e(j, k, b))
                .collect::<Vec<_>>());
        }
    }
    if name == "hexextra" {
        f(&[e(x, 0, 1)]);
        f(&[if stage < 2 { e(y, 3, -1) } else { e(y, 4, 1) }]);
        for j in 0..3 {
            g.facts(&[(x, 3 + j, -2), (y, j, 2)], f);
        }
        g.last(x, y, R[stage % 2], f);
    } else if stage == 0 {
        for i in 0..6 {
            f(&[e(x, i, s.side[i])]);
        }
    } else if stage == 1 {
        g.facts(&[(x, 0, 1), (x, 4, -1)], f);
    } else {
        g.facts(&[(x, 0, 1), (y, 2, -1)], f);
        g.last(x, y, R[stage - 2], f);
    }
    s
}

pub(super) fn table(stage: &str, out: Option<Emit>) -> Result<Sample> {
    let t = TABLES[0];
    let mut s = Sample::new(&SIDE, &[], &[]);
    separation(&mut s, 6, 7, 0);
    for (i, row) in t[..3].iter().enumerate() {
        for (j, &d) in row.iter().enumerate().skip(3) {
            if R.contains(&d) {
                separation(&mut s, i, j, d);
            }
        }
    }
    match stage {
        "Normal" => {}
        "High" | "Low" => {
            s.side.push(if stage == "High" { 2 } else { -2 });
            for d in R {
                s.child(15, d);
            }
        }
        "Outside" => {
            s.side.extend([2, -2]);
            s.extra = 1;
        }
        "PairHH" | "PairHL" | "PairLH" | "PairLL" => {
            s.side
                .extend(stage[4..].bytes().map(|b| if b == b'H' { 2 } else { -2 }))
        }
        _ => bail!("invalid hex table stage {stage}"),
    }
    let Some(f) = out else { return Ok(s) };
    let g = s.sample(f);
    let e = edge(g.n);
    g.reciprocal(f);
    g.companions(&s.children, f);
    for &(i, j, w, _) in &s.returns[..7] {
        g.facts(&[(i, w, 2), (j, w, -2)], f);
    }
    for i in 0..6 {
        let j = i / 3 * 3 + (i + 2) % 3;
        for u in 0..g.rows {
            for v in 0..g.n {
                for d in R {
                    f(&[-e(u, i, 1), -e(v, j, -1), -e(u, v, d)]);
                    f(&[-e(v, i, 1), -e(u, j, -1), -e(u, v, d)]);
                }
            }
        }
    }
    if stage == "Normal" {
        for (i, row) in t.iter().enumerate().take(3) {
            for (j, other) in t.iter().enumerate().take(6).skip(3) {
                g.facts(&[(i, j, row[j]), (j, i, other[i])], f);
            }
        }
        f(&[e(6, 0, 1)]);
        for j in 3..6 {
            f(&[e(6, j, -2)]);
        }
        for (i, j) in [(6, 7), (7, 6)] {
            f(&[-e(i, j, s.side[j])]);
        }
        let mut clause = vec![];
        for (i, row) in t.iter().enumerate() {
            for (j, &d) in row.iter().enumerate() {
                clause.push(-e(i, j, d));
            }
        }
        clause.extend([e(1, 6, 2), e(5, 7, -2)]);
        f(&clause);
        f(&[-e(6, 2, -1), -e(0, 2, 2), -e(2, 0, -1)]);
        return Ok(s);
    }
    for (i, row) in t.iter().enumerate() {
        for (j, &d) in row.iter().enumerate() {
            f(&[e(i, j, d)]);
        }
    }
    for (i, j) in [(6, 7), (7, 6), (1, 6), (5, 7)] {
        f(&[-e(i, j, s.side[j])]);
    }
    match stage {
        "High" | "Low" => {
            for i in 0..8 {
                if SIDE[i] == s.side[15] {
                    f(&std::array::from_fn::<_, 6, _>(|j| -e(15, j, t[i][j])));
                }
            }
        }
        "Outside" => {
            for i in [6, 7] {
                for (j, &d) in t[i].iter().enumerate() {
                    f(&[e(i + 9, j, d)]);
                }
                f(&[-e(g.rows - 1, i + 9, SIDE[i])]);
            }
        }
        _ => {
            // Fourteen additional variables name the two class indices.
            let index = |v: usize, i: usize| 10000 + ((v - 15) * 8 + i) as i32;
            for (v, m) in [(15, 8), (16, 6)] {
                f(&(0..m).map(|i| index(v, i)).collect::<Vec<_>>());
                for i in 0..m {
                    if s.side[v] != SIDE[i] {
                        f(&[-index(v, i)]);
                        continue;
                    }
                    for (j, &d) in t[i].iter().enumerate() {
                        f(&[-index(v, i), e(v, j, d)]);
                    }
                }
            }
            for i in 0..8 {
                for j in 0..6 {
                    if SIDE[i] == s.side[15] && SIDE[j] == s.side[16] {
                        f(&[-index(15, i), -index(16, j), -e(15, 16, t[i][j])]);
                    }
                }
            }
        }
    }
    Ok(s)
}
