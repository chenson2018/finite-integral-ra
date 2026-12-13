//! Conditional companions and reciprocal pairs with parallel signs.
use super::*;

pub(super) fn turns(case: usize, out: Option<Emit>) -> Sample {
    let r = if case == 2 { 1 } else { -1 };
    let mut s = Sample::new(&[2, -2, -2, 0, 0], &[(0, 1, 3, 1), (0, 2, 4, -r)], &[]);
    let options: &[usize] = if case == 2 {
        &[1, 2, 3, 5, 8, 10, 11, 16]
    } else {
        &[1, 2, 3, 4, 8, 9, 10, 12, 13]
    };
    let mut child = [0; 17];
    for &k in options {
        let i = if k < 6 { k / 2 } else { child[(k - 6) / 2] };
        child[k] = s.child(i, R[k % 2]);
    }
    s.witnesses = if case == 2 {
        vec![
            (0, 3, -1, 1),
            (0, 3, -1, -1),
            (3, 1, 1, -1),
            (4, 2, 1, -1),
            (4, 2, -1, -1),
            (0, 6, 1, -1),
        ]
    } else {
        vec![
            (0, 3, -1, 1),
            (0, 3, -1, -1),
            (3, 1, -1, -1),
            (0, 4, -1, 1),
            (4, 2, -1, 1),
        ]
    };
    s.facts = vec![(0, 1, 1), (2, 0, r), (0, 2, -2), (1, 0, 2)];
    let Some(f) = out else { return s };
    let g = s.sample(f);
    let e = edge(g.n);
    g.facts(&s.facts, f);
    for (i, &b) in s.side.iter().enumerate() {
        if case == 0 && b == -2 {
            f(&[e(0, i, -2), -e(i, 0, 1)]);
        }
        if case == 2 && b == 2 {
            f(&[e(1, i, 2), e(i, 1, -2)]);
            f(&[-e(2, i, -1), -e(i, 2, 1)]);
        }
    }
    s
}

pub(super) fn incoming(out: Option<Emit>) -> Sample {
    let mut s = Sample::new(
        &[2, -2, -2, 0, 0],
        &[(0, 2, 3, 1), (0, 1, 4, -1)],
        &[(0, 1, -1)],
    );
    s.witnesses = vec![
        (0, 3, 1, 1),
        (0, 3, -1, 1),
        (0, 3, -1, -1),
        (3, 2, -1, -1),
        (4, 1, 1, -1),
        (4, 1, -1, -1),
        (9, 10, -1, -1),
    ];
    s.children(&[
        (0, 1),
        (1, 1),
        (1, -1),
        (2, 1),
        (2, -1),
        (9, 1),
        (9, -1),
        (11, 1),
        (11, -1),
        (13, 1),
    ]);
    let Some(f) = out else { return s };
    let g = s.sample(f);
    let e = edge(g.n);
    g.facts(&[(0, 2, 1), (0, 1, -2)], f);
    for (h, &b) in s.side.iter().enumerate() {
        if b == 2 {
            f(&[e(h, 2, -2), e(2, h, 2)]);
            f(&[-e(2, h, -1)]);
        }
    }
    for (l, &b) in s.side.iter().enumerate() {
        if b == -2 {
            f(&[e(l, 0, 2)]);
        }
    }
    s
}

pub(super) fn local(out: Option<Emit>) -> Sample {
    let mut s = Sample::new(
        &[2, -2, 0, -2, 0, 2, 0, 2, 0, -2, 0, -2],
        &[
            (0, 1, 2, 1),
            (0, 3, 4, -1),
            (5, 3, 6, 1),
            (7, 3, 8, -1),
            (5, 9, 10, -1),
        ],
        &[(0, 3, -1), (3, 5, -1), (3, 7, 1), (5, 9, -1)],
    );
    s.witnesses = vec![(0, 4, 1, -1), (4, 3, 1, -1), (0, 4, -1, -1), (4, 3, -1, -1)];
    s.extra = 2;
    let Some(f) = out else { return s };
    let g = s.sample(f);
    let e = edge(g.n);
    let (x, y, u) = (16, 17, 11);
    g.facts(
        &[(0, 1, 1), (1, 0, -1), (0, 2, -1), (1, 2, -2), (x, u, -1)],
        f,
    );
    for (i, j) in [(x, 0), (y, 1), (u, 3)] {
        g.inherit(i, j, u, f);
    }
    for (a, b, c) in BAD {
        if a == -1 {
            for k in 0..g.n {
                f(&[-e(y, k, b), -e(x, k, c)]);
                f(&[-e(1, k, b), -e(0, k, c)]);
            }
        }
        if b == -1 {
            for k in 0..g.rows {
                f(&[-e(k, 0, a), -e(k, 1, c)]);
            }
        }
    }
    s
}

// H,L,W,N,V,J,T,P,S and the first seven ordered facts at a failed return.
fn failed_return() -> Sample {
    let mut s = Sample::new(
        &[2, -2, 0, -2, 0, 2, 0, 2, 0],
        &[(0, 1, 2, 1), (0, 3, 4, -1), (5, 3, 6, 1), (7, 1, 8, -1)],
        &[(0, 3, -1), (3, 5, -1), (1, 7, 1)],
    );
    s.facts = vec![
        (0, 1, 1),
        (1, 0, -1),
        (0, 2, -1),
        (1, 2, -2),
        (0, 3, -1),
        (1, 3, 1),
        (3, 1, -1),
    ];
    s
}

// Retain the actual high target u at a low sample y on the joint side w < y.
fn retained(g: Grid, f: Emit) {
    let e = edge(g.n);
    let (u, y, w) = (g.n - 1, g.rows - 6, g.rows - 5);
    f(&[e(y, u, 1)]);
    for (i, j) in [(y, 1), (w, 2), (u, 7)] {
        g.inherit(i, j, u, f);
    }
    g.last(w, y, 2, f);
    for (z, (r, s)) in SIGNS.into_iter().enumerate() {
        g.last(y, w + 1 + z, r, f);
        g.last(w, w + 1 + z, s, f);
    }
}

pub(super) fn separated(case: usize, out: Option<Emit>) -> Sample {
    let mut s = failed_return();
    if case == 0 {
        s.children(&[(7, 1), (7, -1)]);
        s.side.push(2);
        s.witnesses = vec![(0, 2, -1, 1), (0, 4, 1, -1), (4, 3, 1, -1), (6, 3, 1, -1)];
        s.extra = 6;
    } else {
        s.side.push(2);
        s.child(9, -1);
        s.witnesses = vec![(0, 2, -1, -1)];
        s.overlap = true;
    }
    s.facts.extend([(0, 4, 2), (3, 4, -2), (3, 0, 1)]);
    let Some(f) = out else { return s };
    let g = s.sample(f);
    let e = edge(g.n);
    g.facts(&s.facts, f);
    for i in 0..g.n {
        f(&[-e(0, i, 2), -e(1, i, -2)]);
    }
    if case == 1 {
        g.facts(&[(2, 0, -1), (2, 4, 1), (9, 0, 1), (0, 9, 2)], f);
    } else {
        f(&[-e(2, 0, -1), -e(2, 4, 1)]);
        retained(g, f);
    }
    s
}

pub(super) fn next_direct(blue: bool, out: Option<Emit>) -> Sample {
    let mut s = failed_return();
    s.side.push(-2);
    s.children(&[(3, 1), (5, 1), (5, -1), (7, 1), (7, -1), (9, 1), (9, -1)]);
    for &(h, l, w, _) in &s.returns[..4] {
        for (a, b) in SIGNS {
            s.witnesses.extend([(h, w, a, b), (w, l, a, b)]);
        }
    }
    s.side.push(2);
    s.overlap = true;
    s.extra = 6;
    s.facts
        .extend([(5, 6, 2), (3, 6, -2), (5, 1, -2), (1, 5, 2)]);
    let Some(f) = out else { return s };
    let g = s.sample(f);
    let e = edge(g.n);
    g.facts(&s.facts, f);
    for i in 0..g.n {
        for l in [1, 3] {
            f(&[-e(0, i, 2), -e(l, i, -2)]);
        }
    }
    f(&[-e(7, 1, -1), -e(1, 7, -1)]);
    f(&[-e(3, 0, 1), -e(3, 5, 1), -e(5, 3, 1)]);
    retained(g, f);

    // Probe 9 is a negative target at W or at the additional row 63.
    f(&[if blue { e(0, 5, 2) } else { -e(0, 5, 2) }]);
    let p = if blue { 63 } else { 2 };
    g.joint(p, 9, -1, f);
    for w in [2, 4, 6, 8] {
        f(&[-e(p, w, -1), e(9, w, 2)]);
    }
    if !blue {
        return s;
    }
    // This row sees only the initial seven probes.
    for (k, &side) in s.side[..7].iter().enumerate() {
        f(&A.map(|d| e(p, k, d)));
        if side != 0 {
            f(&[-e(p, k, -side)]);
        }
        for (a, b, c) in BAD {
            for j in 0..7 {
                f(&[-e(p, k, a), -e(k, j, b), -e(p, j, c)]);
            }
        }
        if side != 0 {
            for w in [2, 4, 6] {
                for r in R {
                    f(&[-e(p, w, r), -e(p, k, r), e(k, w, -side)]);
                }
            }
        }
    }
    for &(h, l, w, d) in &s.returns {
        for (i, j, r) in [(h, w, 2), (w, l, 2), (h, l, d)] {
            if i.max(j) < 7 {
                for (a, b, c) in BAD {
                    if b == r {
                        f(&[-e(p, i, a), -e(p, j, c)]);
                    }
                }
            }
        }
    }
    for (i, d) in [(0, 1), (5, -1)] {
        for (a, b, c) in BAD {
            if a == d {
                for k in 0..7 {
                    f(&[-e(i, k, c), -e(p, k, b)]);
                }
            }
        }
    }
    s
}

/// At most six separated reciprocal pairs under parallel sign hypotheses.
pub(super) fn six(f: Emit) {
    let n = 7;
    let e = edge(3 * n);
    let active = |i: usize, j: usize| i != j && (j >= 2 * n || i < 2 * n && i % 2 == j % 2);
    for i in 0..3 * n {
        for j in 0..3 * n {
            if !active(i, j) {
                continue;
            }
            exactly_one(A.map(|d| e(i, j, d)), f);
            if j < 2 * n {
                f(&[-e(i, j, -2 * R[j % 2])]);
            }
        }
    }
    for i in 0..3 * n {
        for j in 0..3 * n {
            for k in 0..3 * n {
                if active(i, j) && active(j, k) && active(i, k) {
                    for (a, b, c) in BAD {
                        f(&[-e(i, j, a), -e(j, k, b), -e(i, k, c)]);
                    }
                }
            }
        }
    }
    for i in 0..n {
        let (h, l, w) = (2 * i, 2 * i + 1, 2 * n + i);
        f(&[e(h, w, 2)]);
        f(&[e(l, w, -2)]);
        for j in 0..n {
            if i == j {
                continue;
            }
            let (p, q) = (2 * j, 2 * j + 1);
            f(&[e(p, w, -2), e(q, w, 2)]);
            f(&[-e(p, w, -2), -e(p, h, 2)]);
            f(&[-e(q, w, 2), -e(q, l, -2)]);
            f(&[-e(p, w, 2)]);
            f(&[-e(q, w, -2)]);
        }
    }
    let records: Vec<_> = (1..=3)
        .flat_map(|u| SIGNS.map(|(x, y)| (u, x, y)))
        .collect();
    let record = |i: usize, (u, x, y): (i32, i32, i32), row: &mut Vec<i32>| {
        let (h, l, w) = (2 * i, 2 * i + 1, 2 * n);
        if u & 1 != 0 {
            row.extend([-e(h, w, -2), -e(h, 0, x)]);
        } else {
            row.push(-e(h, w, x));
        }
        if u & 2 != 0 {
            row.extend([-e(l, w, 2), -e(l, 1, y)]);
        } else {
            row.push(-e(l, w, y));
        }
    };
    for i in 1..n {
        for j in i + 1..n {
            for &a in &records {
                for &b in &records {
                    if b <= a {
                        let mut row = Vec::with_capacity(8);
                        record(i, a, &mut row);
                        record(j, b, &mut row);
                        f(&row);
                    }
                }
            }
        }
    }
}
