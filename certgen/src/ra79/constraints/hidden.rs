//! Joint pairs with two ordered misses, and one-way mixed hits.
use super::*;

// The two partner tests only require these witnesses. The indices refer
// to the list built below from returns, the sampled triple and its copies.
const TESTS: [&[usize]; 2] = [
    &[
        0, 2, 3, 4, 5, 7, 12, 14, 16, 17, 18, 19, 24, 25, 31, 48, 66, 68, 69, 73, 74, 77, 97, 101,
        106, 107, 110, 197, 200, 201, 202, 212, 216, 217, 221, 256, 258, 282,
    ],
    &[
        0, 2, 3, 4, 5, 7, 10, 11, 12, 14, 16, 17, 20, 21, 22, 37, 42, 46, 76, 101, 106, 122, 161,
        162, 165, 181, 197, 201, 202, 212, 216, 217, 235, 236, 245, 246, 249, 252,
    ],
];

// The four returns based at W have a conditional end hypothesis. A
// variable after the label matrix records whether each middle is far.
fn guarded_marks(g: Grid, w: usize, risk: &[i32], children: &[Edge], f: Emit) {
    let e = edge(g.n);
    let far = |j: usize| (1 + 4 * g.n * g.rows + j) as i32;
    for i in 0..g.rows {
        for (j, &side) in g.side.iter().enumerate() {
            let b = if side == 0 { risk[j] } else { side };
            if b == 0 {
                continue;
            }
            for d in R {
                let mut row = [-e(i, w, d), -e(i, j, d), e(j, w, -b), 0, 0];
                let mut n = 3;
                if risk[j] != 0 {
                    row[n] = -far(j);
                    n += 1;
                }
                if risk[w] == b {
                    row[n] = far(w);
                    n += 1;
                }
                f(&row[..n]);
            }
        }
    }
    for &(i, j, d) in children {
        let row = [-e(i, w, d), e(j, w, -g.side[j]), far(w)];
        f(&row[..if risk[w] == g.side[j] { 3 } else { 2 }]);
    }
}

pub(super) fn partners(stage: Option<usize>, out: Option<Emit>) -> Sample {
    let mut s = if stage.is_some() {
        Sample::new(
            &[2, -2, 0, -2, 2, 0, 0],
            &[(0, 1, 2, 1), (0, 3, 5, 0), (4, 1, 6, 0)],
            &[],
        )
    } else {
        Sample::new(
            &[2, -2, 0, -2, 0],
            &[(0, 1, 2, 1), (0, 3, 4, -1)],
            &[(0, 1, 1), (0, 3, -1)],
        )
    };
    let mut risk = vec![];
    for b in [2, -2] {
        for d in R {
            risk.push((s.choose(2, b, d) + 1, b));
        }
    }
    let parents: &[usize] = if stage.is_some() {
        &[0, 1, 3, 4, 7, 9, 11, 13]
    } else {
        &[1, 3, 5, 7, 9, 11, 13]
    };
    for &i in parents {
        for d in R {
            s.child(i, d);
        }
    }
    let early = s.side.len();
    for &(i, j, d) in &s.children[..8] {
        let k = s.side.len();
        s.copies.push((i, j, d, k, k + 1));
        s.side.extend([s.side[j], 0]);
    }
    let n = s.side.len();
    let (x, y, z) = (n, n + 1, n + 2);
    let triple = [(x, y, 1), (x, z, 2), (z, y, 2)];
    for &(h, l, w, _) in &s.returns {
        for i in [h, l] {
            s.witnesses.extend(SIGNS.map(|(a, b)| (i, w, a, b)));
        }
    }
    for (i, j, d) in triple {
        for a in A {
            for b in A {
                if legal(d, b, a) {
                    s.witnesses.push((i, j, a, b));
                }
            }
        }
    }
    for &(i, _, _, k, w) in &s.copies {
        for p in [x + i, k] {
            s.witnesses.extend(SIGNS.map(|(a, b)| (p, w, a, b)));
        }
    }
    if let Some(t) = stage {
        s.witnesses = TESTS[t].iter().map(|&i| s.witnesses[i]).collect();
    }
    s.extra = 3;
    let Some(f) = out else { return s };
    let g = s.grid(s.extra);
    let e = edge(n);
    g.labels(f);
    let mut risky = vec![0; n];
    for (w, b) in risk {
        risky[w] = b;
        let far = (1 + 4 * n * g.rows + w) as i32;
        for i in 0..g.rows {
            f(&[-far, -e(i, w, -b)]);
        }
    }
    g.facts(&[(0, 1, -2), (1, 0, 2), (0, 2, -1), (1, 2, 1)], f);
    if let Some(t) = stage {
        g.facts(&[(0, 5, 2), (3, 5, -2), (4, 6, 2), (1, 6, -2)], f);
        for (i, j) in [(0, 3), (3, 0), (4, 1), (1, 4)] {
            f(&[e(i, j, 1), e(i, j, -1)]);
        }
        if t == 0 {
            f(&[-e(3, 0, 1), -e(4, 1, -1), -e(3, 2, 2), -e(4, 2, -2)]);
        } else {
            f(&[
                -e(0, 3, 1),
                -e(1, 4, -1),
                -e(2, 0, 1),
                -e(2, 1, -1),
                -e(1, 5, -1),
                -e(0, 6, 1),
            ]);
        }
    } else {
        g.facts(&[(0, 3, -2), (3, 0, 2)], f);
    }
    for &(h, l, w, d) in &s.returns {
        if d != 0 {
            g.grouped_joint(h, l, d, f);
        }
        g.grouped_joint(h, w, 2, f);
        g.grouped_joint(w, l, 2, f);
        guarded_marks(g, w, &risky, &s.children, f);
        if risky[w] != 0 {
            continue;
        }
        g.overlap(h, l, w, f);
        if stage == Some(1) && d != 0 {
            for (i, j, r) in [(h, l, d), (l, h, -d)] {
                for k in 0..n {
                    let b = &s.side;
                    if b[k] == b[j] {
                        for tail in [e(k, i, r), e(k, w, b[i])] {
                            f(&[
                                -e(i, j, b[j]),
                                -e(j, i, b[i]),
                                e(i, k, b[k]),
                                e(k, i, b[i]),
                                tail,
                            ]);
                        }
                    }
                }
            }
        }
    }
    if stage == Some(1) {
        for &(i, j, d) in &s.children {
            if s.side[i] == 0 {
                continue;
            }
            for &(p, k, r) in &s.children {
                if p == i && d == -r {
                    f(&[-e(i, j, s.side[j]), e(i, k, r)]);
                }
            }
        }
    }
    for i in 0..3 {
        g.inherit(x + i, i, early, f);
    }
    for (i, j, d) in triple {
        g.last(i, j, d, f);
    }
    for &(i, j, r, k, w) in &s.copies {
        g.inherit(k, j, early, f);
        g.inherit(w, j + 1, early, f);
        g.facts(&[(x + i, k, r), (x + i, w, -s.side[k])], f);
        g.grouped_joint(w, k, -s.side[k], f);
        guarded_marks(g, w, &risky, &s.children, f);
    }
    for (v, &(i, j, a, b)) in s.witnesses.iter().enumerate() {
        g.last(i, z + 1 + v, a, f);
        g.last(j, z + 1 + v, b, f);
    }
    g.triangles(f);
    s
}

pub(super) fn negative(out: Option<Emit>) -> Sample {
    let mut s = Sample::new(
        &[2, -2, 0, -2, 0, 2, 0, 0, 0, 2, 0, -2, 0, 2, 0, 2, 0, -2, 0],
        &[(0, 1, 2, 1), (0, 3, 4, -1), (13, 1, 14, 1)],
        &[(0, 1, 1), (0, 3, -1), (8, 9, -1), (8, 11, -1), (1, 13, -1)],
    );
    let (x, y, z) = (19, 20, 21);
    s.copies = vec![(1, 13, -1, 15, 16), (0, 3, -1, 17, 18)];
    s.witnesses = vec![
        (x, z, -1, 1),
        (z, y, -1, 1),
        (15, 16, -1, 1),
        (15, 16, -1, -1),
        (x, 18, -1, 1),
        (x, 18, -1, -1),
        (17, 18, 1, 1),
    ];
    s.extra = 3;
    let Some(f) = out else { return s };
    let witnesses = std::mem::take(&mut s.witnesses);
    s.extra += witnesses.len();
    let g = s.sample(f);
    let e = edge(g.n);
    g.facts(
        &[
            (0, 1, 1),
            (1, 0, 2),
            (0, 7, 2),
            (3, 7, -2),
            (5, 6, 2),
            (1, 6, -2),
        ],
        f,
    );
    for (i, j) in [(0, 3), (3, 0), (1, 5), (5, 1)] {
        f(&[e(i, j, 1), e(i, j, -1)]);
    }
    f(&[-e(3, 0, 1), -e(0, 3, -1)]);
    f(&[-e(1, 13, 2), -e(13, 1, -2)]);
    g.grouped_joint(0, 8, 1, f);
    g.grouped_joint(8, 1, 1, f);
    for j in [9, 11] {
        g.grouped_joint(8, j, -1, f);
        g.grouped_joint(8, j + 1, -s.side[j], f);
        g.grouped_joint(j + 1, j, -s.side[j], f);
    }
    for (p, q) in [(x, 0), (y, 1), (z, 8), (15, 13), (16, 14), (17, 3), (18, 4)] {
        g.inherit(p, q, 15, f);
    }
    for (i, j, d) in [(x, y, -2), (x, z, 1), (z, y, 1)] {
        g.last(i, j, d, f);
    }
    for (p, j) in [(y, 15), (x, 17)] {
        g.facts(&[(p, j, -1), (p, j + 1, -s.side[j])], f);
        g.grouped_joint(j + 1, j, -s.side[j], f);
    }
    for w in [6, 7, 16, 18] {
        g.marks(w, &[], f);
    }
    for (k, &(i, j, a, b)) in witnesses.iter().enumerate() {
        g.last(i, k + 22, a, f);
        g.last(j, k + 22, b, f);
    }
    s.witnesses = witnesses;
    s.extra = 3;
    s
}

pub(super) fn one_way(positive: bool, out: Option<Emit>) -> Sample {
    let mut s = Sample::new(
        &[2, -2, 0, -2, 0, 2, 0, 0, 0],
        &[(0, 1, 2, 1), (0, 3, 4, -1)],
        &[(0, 1, 1), (0, 3, -1)],
    );
    if !positive {
        s.side.push(-2);
    }
    let mut pairs = vec![
        (5, 6, 2),
        (6, 1, 2),
        (0, 7, 2),
        (7, if positive { 3 } else { 9 }, 2),
        (0, 8, 1),
        (8, 1, 1),
    ];
    let sides: &[i32] = if positive { &[2, -2] } else { &[-2] };
    for &b in sides {
        for d in R {
            let j = s.side.len();
            s.side.extend([b, 0]);
            s.children.push((8, j, d));
            pairs.extend([(8, j, d), (8, j + 1, -b), (j + 1, j, -b)]);
        }
    }
    let parents: &[usize] = if positive {
        &[1, 3, 5, 9, 11, 13, 15]
    } else {
        &[1, 3, 5, 9]
    };
    for &i in parents {
        for d in R {
            s.child(i, d);
        }
    }
    let early = s.side.len();
    let mut bounded = vec![6, 7];
    for p in [0, 1, 8] {
        for &(i, j, d) in &s.children {
            if p != i {
                continue;
            }
            let mut k = j;
            if if positive { p != 0 } else { j != 1 } {
                k = s.side.len();
                s.side.push(s.side[j]);
            }
            let w = s.side.len();
            s.side.push(0);
            s.copies.push((p, j, d, k, w));
            pairs.push((w, k, -s.side[k]));
            bounded.push(w);
        }
    }
    let n = s.side.len();
    let x = n + if positive { 7 } else { 0 };
    let (y, z) = (x + 1, x + 2);
    s.witnesses = if positive {
        vec![
            (x, y, 1, 1),
            (x, z, -1, -2),
            (1, 2, 1, 1),
            (0, 4, -1, 1),
            (29, 30, 1, 1),
            (x, 45, 1, -1),
            (z, 58, 1, -1),
        ]
    } else {
        vec![
            (x, y, 1, 1),
            (0, 2, -1, 1),
            (0, 2, -1, -1),
            (0, 4, 1, -1),
            (3, 4, 1, 1),
            (3, 4, -1, 1),
            (3, 4, -1, -1),
            (16, 17, -1, 1),
            (20, 21, 1, 1),
            (20, 21, -1, -1),
            (9, 27, 1, -1),
            (9, 29, 1, 1),
            (x, 30, -1, 1),
            (x, 32, 1, -1),
        ]
    };
    s.extra = 3;
    let Some(f) = out else { return s };
    let g = s.sample_at(if positive { n } else { z + 1 }, f);
    g.facts(&[(0, 1, 1), (1, 0, 2)], f);
    if positive {
        g.facts(&[(0, 3, -1), (3, 0, 1), (0, 7, 2), (3, 7, -2)], f);
    } else {
        g.facts(&[(0, 3, -2), (0, 7, 2), (9, 7, -2)], f);
    }
    g.facts(&[(5, 6, 2), (1, 6, -2)], f);
    let sample = |p| match p {
        0 => x,
        1 => y,
        8 => z,
        _ => unreachable!(),
    };
    for p in [0, 1, 8] {
        g.inherit(sample(p), p, early, f);
    }
    for &(p, j, d, k, w) in &s.copies {
        if k != j {
            g.inherit(k, j, early, f);
        }
        g.inherit(w, j + 1, early, f);
        g.facts(&[(sample(p), k, d), (sample(p), w, -s.side[k])], f);
    }
    pairs.extend([(x, y, -2), (x, z, 1), (z, y, 1)]);
    for (i, j, d) in pairs {
        g.joint(i, j, d, f);
    }
    for w in bounded {
        g.marks(w, &s.children, f);
    }
    s
}

// Negative entries refer to ordinary samples of probe (-entry - 1).
pub(crate) const EXCLUDE_WITNESSES: [[i32; 4]; 6] = [
    [11, 12, 1, 1],
    [11, 12, 1, -1],
    [15, 16, -1, 1],
    [15, 16, -1, -1],
    [-1, -6, -1, 1],
    [-2, -6, 1, -1],
];

pub(super) fn exclude(out: Option<Emit>) -> Sample {
    let mut s = Sample::new(
        &[2, -2, 0, -2, 0, 2, 0, -2, 0, 2, 0, 2, 0, -2, 0, 2, 0],
        &[
            (0, 1, 2, 1),
            (0, 3, 4, 1),
            (5, 1, 6, -1),
            (0, 7, 8, -1),
            (9, 1, 10, -1),
            (11, 3, 12, 1),
        ],
        &[(0, 7, -1), (1, 9, 1), (3, 11, -1)],
    );
    let x = s.side.len() + EXCLUDE_WITNESSES.len();
    let (y, z) = (x + 1, x + 2);
    s.witnesses.extend(
        EXCLUDE_WITNESSES[..4]
            .iter()
            .map(|&[i, j, a, b]| (i as usize, j as usize, a, b)),
    );
    s.extra = 5;
    let Some(f) = out else { return s };
    let g = s.sample(f);
    let e = edge(g.n);
    g.facts(
        &[
            (0, 1, -2),
            (1, 0, 2),
            (0, 3, 1),
            (3, 0, 1),
            (0, 4, 2),
            (3, 4, -2),
            (1, 5, -1),
            (5, 1, -1),
            (1, 6, -2),
            (5, 6, 2),
            (2, 0, 1),
            (2, 1, -1),
            (1, 4, -1),
            (x, 13, -1),
            (x, 14, 2),
            (y, 15, 1),
            (y, 16, -2),
        ],
        f,
    );
    for &(i, j, d) in &s.children {
        f(&[-e(i, j, -d), -e(j, i, s.side[i])]);
    }
    for (i, j, m) in [
        (x, 0, 13),
        (13, 7, 13),
        (14, 8, 13),
        (y, 1, 15),
        (15, 9, 15),
        (16, 10, 15),
        (z, 5, 17),
    ] {
        g.inherit(i, j, m, f);
    }
    for (w, j, d) in [(14, 13, 2), (16, 15, -2)] {
        g.joint(w, j, d, f);
        g.child_marks(w, &s.children, f);
    }
    for (i, j, p) in [(x, y, 1), (x, z, 5), (y, z, 5)] {
        for (a, b, c) in BAD {
            for k in 0..g.n {
                f(&[-e(i, p, a), -e(j, k, b), -e(i, k, c)]);
            }
        }
    }
    for (index, &[i, j, r, t]) in EXCLUDE_WITNESSES.iter().enumerate().skip(4) {
        let p = x + (-i - 1) as usize;
        let guard: Vec<_> = A
            .into_iter()
            .filter(|&d| !legal(d, t, r))
            .map(|d| e(p, (-j - 1) as usize, d))
            .collect();
        for (q, d) in [(p, r), (z, t)] {
            g.last(q, g.n + index, d, &mut |row| f(&[&guard[..], row].concat()));
        }
    }
    s
}
