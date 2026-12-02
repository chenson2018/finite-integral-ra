//! Finite representations from two named combinatorial constructions, for the field `search` of
//! the catalog (see `slow.rs`). Each builds a coloured complete graph and tries the bijections
//! from its colours to the diversity atoms in lexicographic order; the first one that is a
//! representation is the certificate.
//!
//! * `cage8`: the 45 flags (incident duad–syntheme pairs) of the generalized quadrangle W(2) on
//!   six letters, which are the edges of Tutte's 8-cage; two flags are adjacent when they share
//!   the duad or the syntheme, and the colour of a pair is its distance in this graph (1 to 4).
//! * `fibered-quadric`: the 27 points of the elliptic quadric Q-(5,2), with the quadratic form
//!   `x0 x1 + x2 x3 + x4 + x4 x5 + x5` on F2^6, whose 45 lines have three points each, each point
//!   with a fibre F3^2 (243 points). Two points of one fibre have colour 3, two points over
//!   non-collinear points colour 4; over two points of a line `h`, which is the `a`-th line
//!   through the first point and the `b`-th through the second (modulo 4, in the order of the
//!   lines), the colour is 1 when the coordinates `u`, `v` of the fibres agree in direction `a`
//!   and `b` (the value of `u1` for direction 3, of `u0 + a u1` otherwise, modulo 3), and 2
//!   otherwise.

use crate::catalog::{Algebra, Cert};

type Table = Vec<Vec<usize>>;

fn is_table(alg: &Algebra, t: &Table) -> bool {
    let n = t.len();
    (0..n).all(|i| {
        (0..n).all(|j| {
            (t[i][j] == 0) == (i == j)
                && t[i][j] < alg.k
                && t[j][i] == alg.conv[t[i][j]]
                && (0..n).all(|z| alg.ok(t[i][z], t[z][j], t[i][j]))
                && (0..alg.k).all(|a| {
                    (0..alg.k).all(|b| !alg.ok(a, b, t[i][j]) || (0..n).any(|z| t[i][z] == a && t[z][j] == b))
                })
        })
    })
}

/// The 45-point distance colouring of the line graph of Tutte's 8-cage (colours 1 to 4).
fn cage8() -> Table {
    // duads of {0..5} and synthemes (partitions into three duads)
    let duads: Vec<(usize, usize)> = (0..6).flat_map(|a| (a + 1..6).map(move |b| (a, b))).collect();
    let mut synthemes: Vec<[usize; 3]> = Vec::new();
    for (i, &(a, b)) in duads.iter().enumerate() {
        for (j, &(c, d)) in duads.iter().enumerate().skip(i + 1) {
            for (l, &(e, f)) in duads.iter().enumerate().skip(j + 1) {
                let mut all = [a, b, c, d, e, f];
                all.sort();
                if all == [0, 1, 2, 3, 4, 5] {
                    synthemes.push([i, j, l]);
                }
            }
        }
    }
    let flags: Vec<(usize, usize)> =
        (0..synthemes.len()).flat_map(|s| synthemes[s].iter().map(move |&d| (d, s)).collect::<Vec<_>>()).collect();
    let n = flags.len();
    let adj = |x: usize, y: usize| x != y && (flags[x].0 == flags[y].0 || flags[x].1 == flags[y].1);
    (0..n)
        .map(|x| {
            // breadth-first distances from x
            let mut dist = vec![usize::MAX; n];
            dist[x] = 0;
            let mut queue = vec![x];
            let mut i = 0;
            while i < queue.len() {
                let y = queue[i];
                i += 1;
                for z in 0..n {
                    if adj(y, z) && dist[z] == usize::MAX {
                        dist[z] = dist[y] + 1;
                        queue.push(z);
                    }
                }
            }
            dist
        })
        .collect()
}

/// The 243-point colouring over the elliptic quadric Q-(5,2) with fibres F3^2 (colours 1 to 4).
fn fibered_quadric() -> Table {
    let q = |x: usize| {
        let b: Vec<usize> = (0..6).map(|i| (x >> i) & 1).collect();
        (b[0] * b[1] + b[2] * b[3] + b[4] + b[4] * b[5] + b[5]) % 2
    };
    let pts: Vec<usize> = (1..64).filter(|&x| q(x) == 0).collect();
    let idx = |p: usize| pts.iter().position(|&x| x == p);
    let mut lines: Vec<[usize; 3]> = Vec::new();
    for (i, &p) in pts.iter().enumerate() {
        for &r in &pts[i + 1..] {
            if let Some(k) = idx(p ^ r) {
                let mut l = [i, idx(r).unwrap(), k];
                l.sort();
                if !lines.contains(&l) {
                    lines.push(l);
                }
            }
        }
    }
    lines.sort();
    assert!(pts.len() == 27 && lines.len() == 45);
    let np = pts.len();
    let dirs: Vec<Vec<usize>> = (0..np).map(|p| (0..lines.len()).filter(|&h| lines[h].contains(&p)).collect()).collect();
    // links[i][j] = Some((a, b)) for collinear points
    let mut links = vec![vec![None; np]; np];
    for (h, l) in lines.iter().enumerate() {
        for &i in l {
            for &j in l {
                if i != j {
                    let a = dirs[i].iter().position(|&x| x == h).unwrap() % 4;
                    let b = dirs[j].iter().position(|&x| x == h).unwrap() % 4;
                    links[i][j] = Some((a, b));
                }
            }
        }
    }
    let value = |u: (usize, usize), c: usize| if c == 3 { u.1 } else { (u.0 + c * u.1) % 3 };
    let verts: Vec<(usize, (usize, usize))> =
        (0..np).flat_map(|i| (0..3).flat_map(move |u0| (0..3).map(move |u1| (i, (u0, u1))))).collect();
    verts
        .iter()
        .map(|&(i, u)| {
            verts
                .iter()
                .map(|&(j, v)| {
                    if (i, u) == (j, v) {
                        0
                    } else if i == j {
                        3
                    } else {
                        match links[i][j] {
                            None => 4,
                            Some((a, b)) => {
                                if value(u, a) == value(v, b) {
                                    1
                                } else {
                                    2
                                }
                            }
                        }
                    }
                })
                .collect()
        })
        .collect()
}

/// The permutations of `0..n` in lexicographic order.
fn permutations(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![vec![]];
    }
    let mut out = Vec::new();
    for first in 0..n {
        for rest in permutations(n - 1) {
            let mut p = vec![first];
            p.extend(rest.into_iter().map(|x| if x >= first { x + 1 } else { x }));
            out.push(p);
        }
    }
    out
}

/// The search `cage8` or `fibered-quadric`.
pub fn find(alg: &Algebra, search: &str) -> Option<Cert> {
    let (colours, description) = match search.trim() {
        "cage8" => (cage8(), "construction: the distances in the line graph of Tutte's 8-cage"),
        "fibered-quadric" => (fibered_quadric(), "construction: the elliptic quadric Q-(5,2) with fibres F3^2"),
        _ => return None,
    };
    let m = colours.iter().flatten().copied().max()?;
    if m != alg.k - 1 {
        return None;
    }
    for perm in permutations(m) {
        // colour c (1..=m) becomes the atom perm[c - 1] + 1
        let table: Table = colours
            .iter()
            .map(|row| row.iter().map(|&c| if c == 0 { 0 } else { perm[c - 1] + 1 }).collect())
            .collect();
        if is_table(alg, &table) {
            return Some(Cert::Table {
                group: description.to_string(),
                rows: table.iter().map(|r| r.iter().map(|x| x.to_string()).collect()).collect(),
            });
        }
    }
    None
}
