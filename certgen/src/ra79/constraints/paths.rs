//! Paths, incidence matrices and disconnected crossing graphs.
use super::*;
use std::collections::BTreeSet;

pub(crate) fn matrix(case: &str) -> Option<&'static [&'static str]> {
    Some(match case {
        "leaf" => &["1110", "1100", "1001", "0010"],
        "extension" => &["11100", "11000", "10010", "00101"],
        "spider" => &["111", "100", "010", "001"],
        "pair" => &["1100?", "101?0", "1101?", "101?1"],
        "fork" => &["1100", "1010", "1101", "1110"],
        "domino" => &["110", "111", "011"],
        "height" => &["100", "110", "111"],
        "double" => &["111", "011", "101", "110"],
        "both" => &["111", "100", "101", "011"],
        _ => return None,
    })
}

pub(crate) fn inclusions(case: &str) -> &'static [(usize, usize)] {
    match case {
        "height" => &[(0, 1), (0, 2)],
        "pair" => &[(0, 2), (1, 3)],
        "fork" => &[(0, 2), (0, 3), (1, 3)],
        _ => &[],
    }
}

fn alternating(n: usize, b: i32) -> Vec<i32> {
    (0..n).map(|i| b * R[i % 2]).collect()
}

type Adj = Vec<BTreeSet<usize>>;
pub(crate) fn island_graph(case: &str) -> (Vec<i32>, Vec<(usize, usize)>, Adj) {
    let n = (case.as_bytes()[0] - b'0') as usize;
    let leaf = case.ends_with('L');
    let count = if leaf {
        1
    } else {
        (case.as_bytes()[1] - b'0') as usize
    };
    let mut sides = alternating(n, 2);
    let mut edges: Vec<_> = (0..n - 1).map(|i| (i, i + 1)).collect();
    if leaf {
        sides.push(2);
        edges.push((3, n));
    }
    for _ in 0..count {
        let i = sides.len();
        edges.push((i, i + 1));
        sides.extend([2, -2]);
    }
    let mut adj = vec![BTreeSet::new(); sides.len()];
    for &(i, j) in &edges {
        adj[i].insert(j);
        adj[j].insert(i);
    }
    (sides, edges, adj)
}

pub(super) fn graph(name: &str, case: &str, out: Option<Emit>) -> Result<Sample> {
    let mut s = Sample::default();
    let mut edges = vec![];
    let mut adj = vec![];
    let mat = matrix(case);
    if name == "islands" {
        (s.side, edges, adj) = island_graph(case);
        s.facts.push((1, 2, 1));
    } else if let Some(m) = mat {
        s.side = vec![2; m.len()];
        s.side.extend(vec![-2; m[0].len()]);
        for (i, row) in m.iter().enumerate() {
            for (j, b) in row.bytes().enumerate() {
                if b == b'1' {
                    edges.push((i, m.len() + j));
                }
            }
        }
        s.facts.push((0, m.len(), 1));
    } else {
        let n: usize = case.parse()?;
        s.side = alternating(n, 2);
        edges.extend((0..n - 1).map(|i| (i, i + 1)));
        if name == "lengths" {
            s.facts
                .extend([(1, 2, 1), (2, 1, -1), (2, 3, 1), (3, 2, -1)]);
        } else if n == 7 {
            s.facts.extend([(1, 2, 1), (2, 1, 1)]);
        } else {
            if n == 8 {
                edges.insert(1, (0, n - 1));
            }
            let i = if n == 8 { 0 } else { 3 };
            for k in [i, i + 2] {
                s.facts.extend([(k, i + 1, 1), (i + 1, k, -1)]);
            }
        }
    }
    let roots = s.side.len();
    for &(i, j) in &edges {
        let (h, l) = if s.side[i] == 2 { (i, j) } else { (j, i) };
        let w = s.side.len();
        s.side.push(0);
        s.returns.push((h, l, w, 0));
        s.facts.extend([(h, w, 2), (l, w, -2)]);
        for (a, b) in SIGNS {
            s.witnesses.extend([(h, w, a, b), (w, l, a, b)]);
        }
    }
    for i in 0..roots {
        for j in i + 1..roots {
            if s.side[i] == s.side[j] || edges.contains(&(i, j)) {
                continue;
            }
            if mat.is_some_and(|m| m[i].as_bytes()[j - m.len()] == b'?') {
                continue;
            }
            if name != "islands" {
                s.facts.push((i, j, s.side[j]));
            }
            s.red(i, j);
        }
    }
    for i in 0..roots {
        for d in R {
            s.child(i, d);
        }
    }
    let base = s.side.len();
    if name == "lengths" && roots == 10 {
        s.side.extend([2, 2, -2, -2, 2, 2, -2, -2]);
        for i in [base + 6, base + 7] {
            for d in R {
                s.child(i, d);
            }
        }
        s.extra = 2;
    }
    let Some(f) = out else { return Ok(s) };
    let g = s.sample(f);
    let e = edge(g.n);
    if s.extra == 2 {
        // The two generic samples at root 4 agree only on the initial probes.
        let u = g.rows - 2;
        let v = u + 1;
        for (i, d) in [(u, -1), (u, -2), (v, 1), (v, 2)] {
            for k in 0..base {
                for (a, b, c) in BAD {
                    if a == d {
                        f(&[-e(i, k, b), -e(4, k, c)]);
                    }
                }
            }
        }
        for j in 0..8 {
            f(&[e(u + j / 4, base + j, R[j % 2])]);
        }
        let blue = e(v + 1, 0, 1);
        for k in 0..g.n {
            for (a, b, c) in BAD {
                if matches!(a, 2 | -1) {
                    f(&[if a == 2 { -blue } else { blue }, -e(v, k, b), -e(u, k, c)]);
                }
            }
        }
    }
    g.facts(&s.facts, f);
    for (i, &b) in s.side.iter().enumerate() {
        if b != 0 {
            for (j, &c) in s.side.iter().enumerate() {
                if c == -b {
                    f(&[-e(i, j, c), e(j, i, b)]);
                }
            }
        }
    }
    g.companions(&s.children, f);
    match name {
        "islands" => islands(g, &s.children, &adj, f),
        "lengths" => {
            let mut leaves = vec![(0, 1, 2)];
            if matches!(roots, 9 | 10) {
                leaves.push((roots - 1, roots - 2, roots - 3));
            }
            for (x, y, z) in leaves {
                g.facts(&[(x, z, s.side[z]), (z, x, s.side[x])], f);
                for &(i, j, _) in &s.children {
                    if i != x {
                        continue;
                    }
                    for (k, &b) in s.side.iter().enumerate() {
                        if b == s.side[x] {
                            f(&[-e(k, y, -b), e(k, j, -b)]);
                            f(&[e(k, y, -b), -e(k, j, -b)]);
                        }
                    }
                }
            }
        }
        _ => {
            for (j, &c) in s.side.iter().enumerate() {
                if c != -2 {
                    continue;
                }
                for &(i, k) in inclusions(case) {
                    f(&[e(i, j, -2), -e(k, j, -2)]);
                }
                if case == "spider" {
                    for (a, b) in [(1, 2), (1, 3), (2, 3)] {
                        f(&[-e(j, 0, 2), e(j, a, 2), e(j, b, 2)]);
                    }
                }
            }
            if case == "leaf" {
                g.facts(&[(0, 3, 2), (3, 0, 2)], f);
            }
        }
    }
    Ok(s)
}

// The roots have fixed classes. Conditional companions choose among
// adjacent classes, with fresh variables following the label variables.
fn islands(g: Grid, children: &[Edge], adj: &Adj, f: Emit) {
    let e = edge(g.n);
    let mut fresh = (4 * g.rows * g.n) as i32;
    let mut classes: Vec<_> = (0..adj.len()).map(|i| (i, vec![(i, 0)])).collect();
    for &(i, j, _) in children {
        let choices: Vec<_> = adj[i]
            .iter()
            .map(|&k| {
                fresh += 1;
                (k, fresh)
            })
            .collect();
        f(&choices.iter().map(|&(_, v)| v).collect::<Vec<_>>());
        classes.push((j, choices));
    }
    for (pos, (i, left)) in classes.iter().enumerate() {
        let i = *i;
        for &(j, ref right) in &classes[pos + 1..] {
            for &(a, u) in left {
                for &(b, v) in right {
                    let mut row = vec![];
                    if u != 0 {
                        row.push(-u);
                    }
                    if v != 0 {
                        row.push(-v);
                    }
                    let prefix = row.len();
                    let mut add = |tail: &[i32]| {
                        row.truncate(prefix);
                        row.extend(tail);
                        f(&row);
                    };
                    if g.side[i] == g.side[j] {
                        if adj[a].is_subset(&adj[b]) || adj[b].is_subset(&adj[a]) {
                            add(&[e(i, j, g.side[j])]);
                            add(&[e(j, i, g.side[i])]);
                        }
                    } else if !adj[a].contains(&b) {
                        add(&[e(i, j, g.side[j])]);
                    } else {
                        add(&[-e(i, j, g.side[j])]);
                        if adj[a].len() == 1 && adj[b].len() == 1 {
                            for x in 0..g.rows {
                                add(&[e(x, i, g.side[i]), e(x, j, g.side[j])]);
                            }
                        }
                    }
                }
            }
        }
    }
    for (leaf, neighbors) in adj.iter().enumerate() {
        if neighbors.len() != 1 {
            continue;
        }
        let u = *neighbors.first().unwrap();
        for &h in &adj[u] {
            if h == leaf {
                continue;
            }
            for &v in &adj[h] {
                if v == u {
                    continue;
                }
                for d in R {
                    for (i, j, s) in [(u, h, -d), (h, v, -d), (v, h, d)] {
                        f(&[-e(h, u, d), e(i, j, s)]);
                    }
                }
            }
        }
    }
}

/// Two components with prescribed longest paths and optional isolated edges.
pub(super) fn trees(case: &str, out: Option<Emit>) -> Result<Sample> {
    let extra = match case {
        "55d1" | "661" => 1,
        "55d2" => 2,
        _ => 0,
    };
    let n: usize = case[..1].parse()?;
    let m: usize = case[1..2].parse()?;
    let mut s = Sample {
        side: alternating(n, 2),
        ..Sample::default()
    };
    s.side
        .extend(alternating(m, if case.contains('d') { -2 } else { 2 }));
    s.side.extend(alternating(2 * extra, 2));
    let roots = s.side.len();
    let pins = [
        (0, 1, 2, 3),
        (n - 1, n - 2, n - 3, n - 4),
        (n, n + 1, n + 2, n + 3),
        (n + m - 1, n + m - 2, n + m - 3, n + m - 4),
    ];
    let ext: Vec<_> = (n + m..roots).step_by(2).map(|i| (i, i + 1)).collect();
    let mut edges: Vec<_> = (0..n + m - 1)
        .filter(|&i| i + 1 != n)
        .map(|i| (i, i + 1))
        .collect();
    edges.extend_from_slice(&ext);
    let mut members: Vec<_> = (0..roots).map(|i| vec![i]).collect();
    let mut joint = vec![];
    if case != "65" {
        for (i, j) in pins
            .map(|(i, j, _, _)| (i, j))
            .into_iter()
            .chain(ext.iter().copied())
        {
            let a = s.side.len();
            let b = a + 1;
            s.side.extend([s.side[i], s.side[j]]);
            members[i].push(a);
            members[j].push(b);
            joint.extend([(i, j, 1), (a, j, -1), (a, b, 1), (i, b, -1)]);
        }
    }
    for &(i, j) in &edges {
        let (h, l) = if s.side[i] == 2 { (i, j) } else { (j, i) };
        let w = s.side.len();
        s.side.push(0);
        s.returns.push((h, l, w, 0));
        s.red(h, w);
        s.red(l, w);
    }
    if n <= 6 && case != "661" {
        for i in 0..roots {
            for j in i + 1..roots {
                if !edges.contains(&(i, j)) && s.side[i] != s.side[j] {
                    s.red(i, j);
                }
            }
        }
    }
    if case == "65" {
        for (i, j, _, _) in pins {
            for d in R {
                members[j].push(s.child(i, d));
            }
        }
    }
    let Some(f) = out else { return Ok(s) };
    let g = s.sample(f);
    let e = edge(g.n);
    f(&[e(2, 1, 1)]);
    for &(h, l, w, _) in &s.returns {
        g.facts(&[(h, w, 2), (l, w, -2)], f);
    }
    for i in 0..roots {
        for j in 0..roots {
            for &a in &members[i] {
                for &b in &members[j] {
                    if i == j {
                        f(&[e(a, b, s.side[b])]);
                    } else if s.side[i] != s.side[j] {
                        let hit = edges.contains(&(i, j)) || edges.contains(&(j, i));
                        f(&[if hit { -1 } else { 1 } * e(a, b, s.side[b])]);
                    }
                }
            }
        }
    }
    // Leaf independence, separation and signs at the third vertex.
    for (i, j, k, l) in pins {
        for &a in &members[i] {
            g.facts(&[(a, k, s.side[k]), (k, a, s.side[a])], f);
        }
        for &(h, v, w, _) in &s.returns {
            if (members[i].contains(&h) && members[j].contains(&v))
                || (members[i].contains(&v) && members[j].contains(&h))
            {
                for &a in members[i].iter().chain(&members[j]) {
                    f(&[e(a, w, s.side[a])]);
                }
            }
        }
        for d in R {
            for &b in &members[j] {
                f(&[-e(k, j, d), e(k, b, d)]);
                f(&[-e(k, j, d), e(b, k, -d)]);
            }
            for &a in &members[l] {
                f(&[-e(k, j, d), e(k, a, -d)]);
                f(&[-e(k, j, d), e(a, k, d)]);
            }
        }
    }
    for (i, j) in ext {
        for &(h, l, w, _) in &s.returns {
            if h == i && l == j {
                for &a in members[i].iter().chain(&members[j]) {
                    f(&[e(a, w, s.side[a])]);
                }
            }
        }
        for &a in &members[i] {
            for &b in &members[j] {
                for k in 0..g.rows {
                    for (d, r) in SIGNS {
                        f(&[-e(k, a, d), -e(k, b, r)]);
                    }
                }
            }
        }
    }
    for (i, j, d) in joint {
        g.joint(i, j, d, f);
    }
    Ok(s)
}
