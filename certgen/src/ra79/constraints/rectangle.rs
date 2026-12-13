//! Rectangle constraints for retained targets, signs and reciprocal partners.
use super::*;

pub(super) fn transfer(mode: &str, out: Option<Emit>) -> Result<Sample> {
    let mut s = Sample::new(&[2, -2, 0], &[(0, 1, 2, 0)], &[]);
    s.children(&[(0, -1), (1, 1)]);
    s.overlap = mode != "marks";
    s.witnesses = match mode {
        "marks" => vec![(0, 2, -1, -1), (0, 2, -1, 1), (1, 2, 1, -1)],
        "transfer" => {
            s.children(&[(3, 1), (3, -1), (9, 1), (9, -1)]);
            vec![
                (1, 6, 1, 1),
                (1, 6, -1, -1),
                (0, 2, -1, 1),
                (1, 2, 1, -1),
                (0, 4, 1, -1),
                (3, 4, 1, -1),
                (3, 4, -1, 1),
                (1, 6, 1, -1),
            ]
        }
        "table" => {
            s.child(3, -1);
            s.side.push(2); // arbitrary high probe G
            s.children(&[(7, -1), (9, 1), (9, -1)]);
            vec![
                (0, 2, -1, 1),
                (0, 4, 1, 1),
                (0, 4, 1, -1),
                (0, 4, -1, -1),
                (3, 4, -1, 1),
                (3, 4, -1, -1),
                (5, 6, -1, -1),
                (1, 6, 1, 1),
                (1, 6, 1, -1),
                (1, 6, -1, 1),
            ]
        }
        _ => bail!("invalid transfer mode {mode}"),
    };
    let Some(f) = out else { return Ok(s) };
    let g = s.grid(0);
    let e = edge(g.n);
    g.labels(f);
    g.triangles(f);
    for &(i, j, r) in &s.children {
        g.joint(i, j, r, f);
    }
    for &(h, l, w, _) in &s.returns {
        g.joint(h, w, 2, f);
        g.joint(w, l, 2, f);
        g.marks(w, &s.children, f);
        if s.overlap {
            g.overlap(h, l, w, f);
        }
    }
    for (z, &(i, w, r, t)) in s.witnesses.iter().enumerate() {
        g.last(i, g.n + z, r, f);
        g.last(w, g.n + z, t, f);
    }
    g.facts(&[(0, 1, 1), (1, 0, -1), (0, 2, -1)], f);
    for w in 0..g.n {
        f(&[
            -e(0, w, 2),
            -e(if mode == "transfer" { 3 } else { 1 }, w, -2),
        ]);
    }
    if mode == "table" {
        f(&[e(0, 3, -2)]);
    }
    f(&transfer_goal(mode, g.n));
    Ok(s)
}

// Negation of the full conjunction, including the auxiliary conclusions.
pub(crate) fn transfer_goal(mode: &str, n: usize) -> Vec<i32> {
    let e = edge(n);
    match mode {
        "marks" => vec![-e(1, 2, -2), -e(1, 3, 1), -e(3, 1, -1)],
        "transfer" => vec![
            -e(1, 3, 1),
            -e(3, 1, -1),
            -e(9, 10, 2),
            -e(3, 10, -2),
            -e(9, 1, -2),
            -e(1, 9, 2),
        ],
        "table" => vec![
            -e(3, 0, 2),
            -e(0, 4, 1),
            -e(3, 4, -1),
            -e(1, 4, 2),
            -e(0, 8, 1),
            -e(7, 0, -1),
            -e(0, 7, 2),
            -e(1, 8, 2),
            -e(3, 8, -2),
            -e(7, 8, 2),
        ],
        _ => unreachable!(),
    }
}

pub(super) fn targets(name: &str, out: Option<Emit>) -> Sample {
    let mut s = Sample::new(&[2], &[], &[]);
    match name {
        "parallel_target" => {
            s = Sample::new(&[2, -2, 0, -2], &[(0, 1, 2, 1)], &[]);
            s.children(&[(1, 1), (1, -1), (3, -1), (6, 1), (8, 1)]);
            s.side.push(-2);
            s.extra = 3;
        }
        "hit" => {
            s.children(&[(0, 1), (0, -1), (1, 1), (3, -1)]);
            s.side.extend([-2, 0, -2, 0, 2, 0]);
            s.extra = 6;
        }
        _ => {
            s.children(&[(0, 1), (0, -1), (1, 1), (1, -1), (3, -1)]);
            s.side.extend([-2, 0, -2, 0]);
            s.extra = 5;
        }
    }
    let Some(f) = out else { return s };
    let g = s.grid(s.extra);
    let e = edge(g.n);
    let (x, y) = (15, 16);
    g.labels(f);
    g.triangles(f);
    match name {
        "parallel_target" => {
            g.facts(&[(0, 1, 1), (0, 3, 1), (3, 0, 1)], f);
            f(&[-e(1, 2, -2), -e(0, 2, 2)]);
        }
        "hit" => {
            g.facts(&[(0, 1, -2), (0, 3, -2)], f);
            f(&[e(1, 0, 1), e(1, 0, -1)]);
        }
        _ => {
            g.facts(&[(0, 1, -2), (0, 3, 1)], f);
            f(&[-e(1, 5, 2), -e(1, 7, 2)]);
        }
    }
    for &(i, j, d) in &s.children {
        g.grouped_joint(i, j, d, f);
    }
    for &(h, l, w, _) in &s.returns {
        g.grouped_joint(h, w, 2, f);
        g.grouped_joint(w, l, 2, f);
        g.marks(w, &s.children, f);
    }
    if name == "parallel_target" {
        for (i, p) in [(x, 0), (14, 3)] {
            g.inherit(i, p, 14, f);
        }
        f(&[e(x, 14, -1)]);
        g.last(x, 16, -1, f);
        // Only the earlier columns are prescribed from the second sample.
        for (a, b, c) in BAD {
            if a == -1 {
                for k in 0..14 {
                    f(&[-e(16, k, b), -e(2, k, c)]);
                }
            }
        }
        g.last(x, 17, -1, f);
        g.last(3, 17, 1, f);
        return s;
    }
    let early = if name == "hit" { 9 } else { 11 };
    g.inherit(x, 0, early, f);
    for (u, n, d) in [(early, 1, 1), (early + 2, 3, -1)] {
        g.inherit(u, n, early, f);
        g.inherit(u + 1, n + 1, early, f);
        g.facts(&[(x, u, d), (x, u + 1, 2)], f);
        g.grouped_joint(u + 1, u, 2, f);
    }
    let tests = if name == "hit" {
        for (i, p) in [(y, 1), (13, 5), (14, 6)] {
            g.inherit(i, p, 13, f);
        }
        g.last(x, y, -2, f);
        g.facts(&[(y, 13, 1), (y, 14, -2)], f);
        g.grouped_joint(13, 14, 2, f);
        g.marks(14, &[], f);
        [
            (x, y, 17, 1, 1),
            (x, y, 18, 1, -1),
            (1, 2, 19, 1, -1),
            (1, 6, 20, 1, -1),
        ]
    } else {
        [
            (x, 3, 16, -1, 1),
            (1, 2, 17, 1, -1),
            (3, 10, 18, 1, 1),
            (3, 10, 19, 1, -1),
        ]
    };
    for (i, j, k, a, b) in tests {
        g.last(i, k, a, f);
        g.last(j, k, b, f);
    }
    s
}

pub(super) fn mismatch(out: Option<Emit>) -> Sample {
    let mut s = Sample::new(
        &[2, -2, 0, 2, 0, 2, 0, -2, 0, -2, 0],
        &[(0, 1, 2, -1), (3, 1, 4, -1), (5, 1, 6, 1), (3, 7, 8, 1)],
        &[(0, 1, -1), (1, 3, 1), (1, 5, -1), (3, 7, 1)],
    );
    let (x, y) = (15, 16);
    s.witnesses = vec![(0, 2, -1, 1), (6, 1, -1, 1), (8, 7, -1, -1), (x, y, -1, -1)];
    s.extra = 2;
    let Some(f) = out else { return s };
    let g = s.sample(f);
    let e = edge(g.n);
    g.facts(&[(0, 1, 1), (1, 0, 2), (y, 9, -1), (y, 10, 2)], f);
    for (i, j) in [(x, 1), (y, 0), (9, 1), (10, 2)] {
        g.inherit(i, j, 9, f);
    }
    for (a, b, c) in BAD {
        if a == 2 {
            for k in 0..g.n {
                f(&[-e(y, k, b), -e(x, k, c)]);
                f(&[-e(9, k, b), -e(10, k, c)]);
            }
        }
        if b == 2 {
            for i in 0..g.rows {
                f(&[-e(i, 10, a), -e(i, 9, c)]);
            }
        }
    }
    g.marks(10, &s.children, f);
    s
}

pub(super) fn paired(out: Option<Emit>) -> Sample {
    let mut s = Sample::new(
        &[2, -2, 2, 0, 0, -2, 0, 2, 0, 2, 0, 0, -2, 0, 2, 0],
        &[
            (0, 1, 3, 1),
            (2, 1, 4, -1),
            (0, 5, 6, -1),
            (7, 5, 8, -1),
            (9, 5, 10, 1),
        ],
        &[(0, 1, 1), (0, 5, -1), (5, 7, 1), (5, 9, -1)],
    );
    let (x, y) = (28, 29);
    s.witnesses = vec![
        (1, 4, 1, -1),
        (0, 6, 1, 1),
        (0, 6, 1, -1),
        (5, 6, 1, 1),
        (5, 6, -1, 1),
        (9, 10, -1, -1),
        (5, 10, -1, -1),
        (x, 11, -1, 1),
        (1, 11, -1, 1),
        (y, 15, -1, 1),
        (y, 15, -1, -1),
        (14, 15, 1, 1),
    ];
    s.extra = 2;
    let Some(f) = out else { return s };
    let g = s.sample(f);
    g.facts(
        &[
            (0, 1, 1),
            (1, 0, 2),
            (0, 5, -2),
            (2, 4, 2),
            (1, 4, -2),
            (0, 2, 2),
            (2, 0, 1),
            (2, 1, -1),
        ],
        f,
    );
    for (i, j, m) in [
        (x, 0, 11),
        (11, 3, 11),
        (12, 5, 11),
        (13, 6, 11),
        (y, 5, 14),
        (14, 9, 14),
        (15, 10, 14),
    ] {
        g.inherit(i, j, m, f);
    }
    for (p, k, w, d) in [(x, 1, 11, 1), (x, 12, 13, -1), (y, 14, 15, -1)] {
        g.facts(&[(p, k, d), (p, w, -s.side[k])], f);
        g.joint(w, k, -s.side[k], f);
        g.child_marks(w, &s.children, f);
    }
    s
}

pub(super) fn unpaired_sign(out: Option<Emit>) -> Sample {
    let mut s = Sample::new(&[2], &[], &[]);
    s.children(&[
        (0, 1),
        (0, -1),
        (1, 1),
        (1, -1),
        (3, 1),
        (3, -1),
        (5, 1),
        (7, 1),
        (9, -1),
    ]);
    s.side.extend([2, 0, 2, 0, 2, 0]);
    s.witnesses = vec![
        (0, 2, -1, 1),
        (0, 4, 1, -1),
        (0, 4, -1, -1),
        (4, 3, 1, -1),
        (4, 3, -1, 1),
        (5, 6, -1, 1),
        (5, 6, -1, -1),
        (6, 1, -1, -1),
        (7, 8, 1, -1),
        (8, 1, -1, 1),
        (9, 10, 1, -1),
        (10, 3, 1, 1),
        (10, 3, 1, -1),
    ];
    s.extra = 3;
    let Some(f) = out else { return s };
    let g = s.sample(f);
    let e = edge(g.n);
    let (x, y, z) = (g.rows - 3, g.rows - 2, g.rows - 1);
    g.facts(
        &[
            (0, 1, 1),
            (0, 3, -1),
            (y, 19, -1),
            (z, 21, 1),
            (z, 23, -1),
            (y, 20, -2),
            (z, 22, -2),
            (z, 24, -2),
        ],
        f,
    );
    for (i, j, m) in [
        (x, 0, 19),
        (y, 1, 19),
        (19, 7, 19),
        (20, 8, 19),
        (z, 3, 21),
        (21, 9, 21),
        (22, 10, 21),
        (23, 11, 21),
        (24, 12, 21),
    ] {
        g.inherit(i, j, m, f);
    }
    for (i, &b) in s.side.iter().enumerate() {
        if b == -2 {
            f(&[e(0, i, -2), e(i, 0, 2)]);
        }
    }
    g.last(x, y, 1, f);
    g.last(x, z, -1, f);
    for j in [19, 21, 23] {
        g.joint(j, j + 1, 2, f);
    }
    s
}

pub(super) fn unpaired_path(sign: i32, out: Option<Emit>) -> Sample {
    let mut s = Sample::new(
        &[2, -2, -2, 2, 2, -2, 0, 0, 0, 0, 0],
        &[
            (0, 1, 6, 1),
            (0, 2, 7, -1),
            (3, 2, 8, 1),
            (4, 1, 9, -1),
            (4, 5, 10, -sign),
        ],
        &[],
    );
    let steps: &[(usize, i32)] = if sign == -1 {
        &[(0, -1), (3, -1), (4, -1), (5, 1)]
    } else {
        &[(4, 1), (4, -1), (5, -1)]
    };
    for &(h, l, w, _) in &s.returns {
        for (i, j) in [(h, w), (w, l)] {
            s.witnesses.extend(SIGNS.map(|(a, b)| (i, j, a, b)));
        }
    }
    for &(p, d) in steps {
        let j = s.child(p, d);
        s.red(p, j + 1);
        s.red(j + 1, j);
    }
    if sign == -1 {
        s.extra = 4;
    }
    let Some(f) = out else { return s };
    let g = s.sample(f);
    let e = edge(g.n);
    if sign == -1 {
        for (index, (u, v)) in SIGNS.into_iter().enumerate() {
            let guard: Vec<_> = A
                .into_iter()
                .filter(|&d| !legal(d, v, u))
                .map(|d| e(0, 3, d))
                .collect();
            g.witness(g.n + s.witnesses.len() + index, (0, 3, u, v), &guard, f);
        }
    }
    g.facts(
        &[
            (0, 1, 1),
            (1, 0, 2),
            (2, 0, 1),
            (0, 2, -2),
            (3, 2, 1),
            (2, 3, -1),
            (3, 8, 2),
            (2, 8, -2),
            (1, 4, 1),
            (4, 1, -2),
            (4, 10, 2),
            (5, 10, -2),
            (5, 4, sign),
        ],
        f,
    );
    for i in 0..2 {
        for j in 0..g.n {
            if s.side[j] != -s.side[i] {
                continue;
            }
            f(&[e(i, j, s.side[j]), e(j, i, s.side[i])]);
            f(&[-e(i, j, -1)]);
            f(&[-e(j, i, -1)]);
            for k in 0..g.n {
                f(&[-e(i, k, s.side[i]), -e(j, k, s.side[j])]);
            }
        }
    }
    if sign == -1 {
        f(&[e(0, 11, -2)]);
    }
    s
}

pub(super) fn partner_sign(case: usize, out: Option<Emit>) -> Sample {
    let mut s = Sample::new(
        &[2, -2, 0, -2, 0, 2, 0],
        &[
            (0, 1, 2, 1),
            (0, 3, 4, -1),
            (5, 1, 6, if case == 0 { 1 } else { -1 }),
        ],
        &[(0, 1, 1), (0, 3, -1)],
    );
    s.facts = vec![(0, 1, 1), (0, 3, -2), (5, 6, 2), (1, 6, -2)];
    let mut guards = vec![(3, -1, 1)];
    let mut samples = vec![3];
    let mut keep = vec![(0, -1)];
    match case {
        0 => {
            s.children(&[(1, 1), (3, -1)]);
            s.facts.extend([(5, 1, 1), (1, 5, -1)]);
            s.witnesses = vec![(0, 2, -1, 1), (0, 4, 1, -1), (4, 3, 1, -1)];
        }
        1 => {
            s.children(&[(1, -1), (3, -1), (7, 1)]);
            s.facts.extend([(5, 1, -1), (1, 5, 1), (5, 0, 2)]);
            s.witnesses = vec![(2, 1, 1, -1), (0, 4, 1, -1)];
            guards.push((3, -2, -1));
        }
        _ => {
            s.children(&[(1, -1), (3, 1)]);
            s.facts.extend([(5, 1, -1), (1, 5, 1), (0, 5, -1)]);
            s.witnesses = vec![(0, 2, 1, 1), (0, 2, -1, 1), (4, 3, -1, -1)];
            samples.insert(0, 1);
            keep.push((1, -1));
        }
    }
    let n = s.side.len() + 2 * keep.len();
    let x = n + s.witnesses.len() + guards.len();
    let mut inherit = vec![];
    let mut late = vec![];
    let mut arr = [0; 4];
    for (idx, i) in std::iter::once(0)
        .chain(samples.iter().copied())
        .enumerate()
    {
        let h = x + idx;
        arr[i] = h;
        let size = s.side.len();
        inherit.push((h, i, size));
        for &(p, j, d) in &s.children {
            if p != i || !keep.contains(&(i, d)) {
                continue;
            }
            let k = s.side.len();
            s.side.extend([s.side[j], 0]);
            s.copies.push((i, j, d, k, k + 1));
            inherit.extend([(k, j, size), (k + 1, j + 1, size)]);
            s.facts.extend([(h, k, d), (h, k + 1, s.side[i])]);
            late.push((k + 1, k, s.side[i]));
        }
    }
    s.extra = guards.len() + samples.len() + 1;
    let Some(f) = out else { return s };
    let g = s.sample(f);
    let e = edge(n);
    g.facts(&s.facts, f);
    for (i, j, size) in inherit {
        g.inherit(i, j, size, f);
    }
    for (j, &b) in s.side.iter().enumerate() {
        if b == -2 {
            f(&[e(0, j, -2), e(j, 0, 2)]);
            f(&[-e(0, j, -1)]);
            f(&[-e(j, 0, -1)]);
        }
    }
    for (i, j, d) in late {
        g.joint(i, j, d, f);
    }
    for i in samples {
        for (a, b, c) in BAD {
            for k in 0..n {
                f(&[-e(0, i, a), -e(arr[i], k, b), -e(x, k, c)]);
            }
        }
    }
    for (idx, (i, u, v)) in guards.into_iter().enumerate() {
        let guard: Vec<_> = A
            .into_iter()
            .filter(|&d| !legal(d, v, u))
            .map(|d| e(0, i, d))
            .collect();
        g.witness(n + s.witnesses.len() + idx, (x, arr[i], u, v), &guard, f);
    }
    s
}
