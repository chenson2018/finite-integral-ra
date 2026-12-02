//! A slow, independent implementation of the pebble game of `game.rs`, to check it on small
//! examples: every level is a hash map of the isomorphism classes of the consistent networks, by
//! the least code over all orders of the points, and the rounds are repeated until nothing
//! changes. A network on `n` points is dead when a subnetwork on `n - 1` points is, or when some
//! cycle `x ; y >= m[i][j]` (or `x ; x~ >= 1'` at a point `i`) that no point witnesses has no
//! extension by a witness that is alive: for `n + 1 < pebbles` the class of the extension, and
//! for the top level the classes of its subnetworks on `n` points that contain the witness.

use crate::catalog::Algebra;
use std::collections::HashMap;

type M = [[u8; 9]; 9];

/// The least code over all orders of the points `pts` of `m`, by a search over the orders
/// with a bound on the prefix.
fn least(m: &M, pts: &[usize]) -> u64 {
    let n = pts.len();
    fn rec(m: &M, pts: &[usize], ord: &mut Vec<usize>, used: &mut [bool; 9], code: u64, best: &mut u64) {
        let n = pts.len();
        let j = ord.len();
        if j == n {
            *best = (*best).min(code);
            return;
        }
        let rem: usize = (j + 1..n).sum();
        for v in 0..n {
            if used[v] {
                continue;
            }
            let mut c = code;
            for &u in ord.iter() {
                c = c << 2 | (m[pts[u]][pts[v]] - 1) as u64;
            }
            if c > *best >> (2 * rem) {
                continue;
            }
            used[v] = true;
            ord.push(v);
            rec(m, pts, ord, used, c, best);
            ord.pop();
            used[v] = false;
        }
    }
    if n <= 1 {
        return 0;
    }
    let mut best = u64::MAX;
    rec(m, pts, &mut Vec::new(), &mut [false; 9], 0, &mut best);
    best
}

fn decode(conv: &[usize], n: usize, mut c: u64) -> M {
    let mut m = [[0u8; 9]; 9];
    for j in (1..n).rev() {
        for i in (0..j).rev() {
            let l = (c & 3) as u8 + 1;
            c >>= 2;
            m[i][j] = l;
            m[j][i] = conv[l as usize] as u8;
        }
    }
    m
}

/// The labellings `e` of the edges from the points `0..n` of `m` to a new point such that all
/// triangles are cycles, and `e[i] = x`, `e[j]` the converse of `y` when given.
fn extensions(alg: &Algebra, m: &M, n: usize, fixed: Option<(usize, usize, usize, usize)>) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut e = vec![0u8; n];
    fn rec(alg: &Algebra, m: &M, n: usize, fixed: Option<(usize, usize, usize, usize)>, e: &mut Vec<u8>, t: usize, out: &mut Vec<Vec<u8>>) {
        if t == n {
            out.push(e.clone());
            return;
        }
        for l in 1..alg.k {
            if let Some((i, j, x, y)) = fixed {
                if (t == i && l != x) || (t == j && alg.conv[l] != y) {
                    continue;
                }
            }
            if (0..t).all(|s| alg.ok(m[s][t] as usize, l, e[s] as usize) && alg.ok(m[t][s] as usize, e[s] as usize, l)) {
                e[t] = l as u8;
                rec(alg, m, n, fixed, e, t + 1, out);
            }
        }
    }
    rec(alg, m, n, fixed, &mut e, 0, &mut out);
    out
}

/// Plays the game, unless a level has more than `limit` classes; returns whether the single point dies, and the numbers of classes on
/// `0, 1, ...` points that are alive at the fixed point (empty when refuted).
pub fn play(alg: &Algebra, pebbles: usize, limit: usize) -> Option<(bool, Vec<usize>)> {
    let top = pebbles - 1;
    let k = alg.k;
    let conv = alg.conv.clone();
    let all: Vec<usize> = (0..9).collect();
    // levels[n]: class code -> alive
    let mut levels: Vec<HashMap<u64, bool>> = vec![HashMap::new(); top + 1];
    levels[1].insert(0, true);
    for n in 1..top {
        let mut next = HashMap::new();
        for &c in levels[n].keys() {
            let mut m = decode(&conv, n, c);
            for e in extensions(alg, &m, n, None) {
                for i in 0..n {
                    m[i][n] = e[i];
                    m[n][i] = conv[e[i] as usize] as u8;
                }
                m[n][n] = 0;
                next.insert(least(&m, &all[..n + 1]), true);
            }
        }
        if next.len() > limit {
            return None;
        }
        levels[n + 1] = next;
    }
    loop {
        let mut changed = false;
        for n in (1..=top).rev() {
            let codes: Vec<u64> = levels[n].iter().filter(|x| *x.1).map(|x| *x.0).collect();
            for c in codes {
                let mut m = decode(&conv, n, c);
                let sub_dead = n > 1
                    && (0..n).any(|q| {
                        let pts: Vec<usize> = (0..n).filter(|&x| x != q).collect();
                        !levels[n - 1][&least(&m, &pts)]
                    });
                let mut dead = sub_dead;
                if !dead {
                    // the cycles to witness, as (i, j, x, y): a point w with m[i][w] = x and
                    // m[w][j] = y; for i = j, y is the converse of x
                    let mut cycles = Vec::new();
                    for i in 0..n {
                        for j in 0..n {
                            for x in 1..k {
                                for y in 1..k {
                                    let need = if i == j { y == conv[x] } else { alg.ok(x, y, m[i][j] as usize) };
                                    if need && !(0..n).any(|w| w != i && w != j && m[i][w] as usize == x && m[w][j] as usize == y) {
                                        cycles.push((i, j, x, y));
                                    }
                                }
                            }
                        }
                    }
                    for (i, j, x, y) in cycles {
                        let mut ok = false;
                        for e in extensions(alg, &m, n, Some((i, j, x, y))) {
                            for a in 0..n {
                                m[a][n] = e[a];
                                m[n][a] = conv[e[a] as usize] as u8;
                            }
                            m[n][n] = 0;
                            let alive = if n < top {
                                levels[n + 1][&least(&m, &all[..n + 1])]
                            } else {
                                (0..n).all(|q| {
                                    let pts: Vec<usize> = (0..=n).filter(|&x| x != q).collect();
                                    levels[n].get(&least(&m, &pts)).copied().unwrap_or(false)
                                })
                            };
                            if alive {
                                ok = true;
                                break;
                            }
                        }
                        if !ok {
                            dead = true;
                            break;
                        }
                    }
                }
                if dead {
                    levels[n].insert(c, false);
                    changed = true;
                }
            }
        }
        if !levels[1][&0] {
            return Some((true, Vec::new()));
        }
        if !changed {
            let mut counts = vec![0];
            for l in levels.iter().skip(1) {
                counts.push(l.values().filter(|&&a| a).count());
            }
            return Some((false, counts));
        }
    }
}

/// `certgen gametest <s> <n> <seed> <count> <pebbles> <limit>`: compares the game of `game.rs`
/// with this one on `count` random sets of cycles of the type, which need not be algebras.
pub fn test(args: &[String]) {
    let p: Vec<usize> = args.iter().map(|x| x.parse().unwrap()).collect();
    let (s, n, mut seed, count, pebbles, limit) = (p[0], p[1], p[2] as u64, p[3], p[4], p[5]);
    let symm: Vec<String> = ["a", "b", "c", "d"][..s].iter().map(|x| x.to_string()).collect();
    let nsymm: Vec<String> = ["r", "s"][..n].iter().map(|x| x.to_string()).collect();
    let mut names: Vec<String> = symm.clone();
    for r in &nsymm {
        names.push(r.clone());
        names.push(format!("{r}~"));
    }
    let mut rnd = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as u32
    };
    let (mut same, mut differ, mut skipped, mut refuted) = (0, 0, 0, 0);
    // `GAMETEST_Q=lo,hi`: the percentage of the triples that are cycles, uniform in `lo..hi`
    let (lo, hi): (u32, u32) = std::env::var("GAMETEST_Q")
        .ok()
        .map(|x| {
            let v: Vec<u32> = x.split(',').map(|y| y.parse().unwrap()).collect();
            (v[0], v[1])
        })
        .unwrap_or((30, 90));
    for case in 0..count {
        // every class of diversity cycles (a triple and its images under the symmetries) is
        // taken with probability `q` percent
        let q = lo + rnd() % (hi - lo);
        let mut cycles = Vec::new();
        let mut covered: Vec<String> = Vec::new();
        for x in &names {
            for y in &names {
                for z in &names {
                    let t = format!("{x}{y}{z}");
                    if covered.contains(&t) {
                        continue;
                    }
                    let one = Algebra::new(&symm, &nsymm, std::slice::from_ref(&t));
                    for (a, b, c) in one.triples() {
                        if a != 0 && b != 0 && c != 0 {
                            covered.push(format!("{}{}{}", one.names[a], one.names[b], one.names[c]));
                        }
                    }
                    if rnd() % 100 < q {
                        cycles.push(t);
                    }
                }
            }
        }
        let alg = Algebra::new(&symm, &nsymm, &cycles);
        let Some((slow_dead, slow_counts)) = play(&alg, pebbles, limit) else {
            skipped += 1;
            continue;
        };
        let (fast, fast_counts) = crate::game::play_stats(&alg, pebbles, 1);
        let fast_dead = fast.is_some();
        // whether the game with one pebble less refutes too (a case where the last pebble
        // matters is the interesting one)
        let fewer = crate::game::play(&alg, pebbles - 1, 1).is_some();
        let ok = slow_dead == fast_dead && slow_counts == fast_counts;
        refuted += usize::from(slow_dead);
        if ok {
            same += 1;
        } else {
            differ += 1;
        }
        println!(
            "case {case}: {} cycles, slow {} {:?}, fast {} {:?}{}{}",
            cycles.len(),
            if slow_dead { "refuted" } else { "survived" },
            slow_counts,
            if fast_dead { "refuted" } else { "survived" },
            fast_counts,
            if ok { "" } else { "  MISMATCH" },
            if fast_dead && !fewer { "  (only with the last pebble)" } else if !fast_dead { "" } else { "  (also with one less)" }
        );
    }
    println!("{same} agree ({refuted} refuted), {differ} differ, {skipped} skipped");
}
