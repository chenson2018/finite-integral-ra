//! The search `factor-cycles` (see `slow.rs`): witness bundles for an algebra with four
//! symmetric diversity atoms in which one ordered factorization `x;x` is missing on an atom `f`,
//! as a certificate of patches (`patches.rs`). For every choice of distinct atoms `f`, `x`, `g`,
//! `s` (default, trigger, repair, secondary) and every piece of 2 to 10 points (a cycle of `x`
//! edges, its complement, the complete graph, or circular distances), each demand that the piece
//! does not keep witnessed gets a patch built from copies of the piece along arms from the two
//! ends; an old point gets `f` from a new point, or `g` when both meet the same end in `x`, and
//! the pair of a witness is skipped. The first choice whose certificate passes `patches::check`
//! is returned. The loops have a fixed order, so the certificate is deterministic. Written by
//! another agent (codex-factor).
use crate::catalog::{Algebra, Cert, PatchTile};
use crate::patches::{self, Data, Tile};
use std::collections::{BTreeMap, BTreeSet};

type Matrix = Vec<Vec<usize>>;
type Pair = (usize, usize);
type Hard = [BTreeSet<Pair>; 5];

fn matrix(n: usize, f: impl Fn(usize, usize) -> usize) -> Matrix {
    (0..n).map(|i| (0..n).map(|j| f(i, j)).collect()).collect()
}

fn piece(
    a: &Algebra,
    n: usize,
    x: usize,
    s: usize,
    near: impl Fn(usize, usize) -> bool,
) -> Option<Matrix> {
    let m = matrix(n, |i, j| {
        if i == j {
            0
        } else if near(i, j) {
            x
        } else {
            s
        }
    });
    (0..n)
        .all(|i| (0..i).all(|j| (0..j).all(|k| a.ok(m[i][j], m[j][k], m[i][k]))))
        .then_some(m)
}

struct Bundle<'a> {
    a: &'a Algebra,
    far: usize,
    trigger: usize,
    repair: usize,
    secondary: usize,
    piece: Matrix,
    use_edge: BTreeMap<usize, Pair>,
    hard: Hard,
    data: Data,
}

impl<'a> Bundle<'a> {
    fn new(
        a: &'a Algebra,
        far: usize,
        trigger: usize,
        repair: usize,
        secondary: usize,
        piece: Matrix,
    ) -> Option<Self> {
        let n = piece.len();
        let mut hard: Hard = Default::default();
        let mut use_edge = BTreeMap::new();
        for t in [trigger, secondary] {
            let mut common: Option<BTreeSet<Pair>> = None;
            for i in 0..n {
                for j in 0..n {
                    if piece[i][j] != t {
                        continue;
                    }
                    use_edge.entry(t).or_insert((i, j));
                    let available: BTreeSet<Pair> = (0..n)
                        .filter(|&z| z != i && z != j)
                        .map(|z| (piece[i][z], piece[z][j]))
                        .collect();
                    common = Some(common.map_or_else(
                        || available.clone(),
                        |old: BTreeSet<Pair>| old.intersection(&available).copied().collect(),
                    ));
                }
            }
            hard[t] = common?;
        }
        let ok = (0..125).map(|i| a.ok(i / 25, i / 5 % 5, i % 5)).collect();
        let bits = (0..125)
            .map(|i| hard[i / 25].contains(&(i / 5 % 5, i % 5)))
            .collect();
        let data = Data {
            m: 5,
            conv: (0..5).collect(),
            ok,
            proj: (0..5).collect(),
            hard: bits,
            tiles: vec![],
            allow: vec![],
            plans: vec![],
        };
        Some(Self {
            a,
            far,
            trigger,
            repair,
            secondary,
            piece,
            use_edge,
            hard,
            data,
        })
    }

    fn arm(
        &self,
        copies: &mut Vec<Vec<usize>>,
        size: &mut usize,
        mut u: usize,
        v: usize,
        steps: &[usize],
    ) {
        for (h, t) in steps.iter().enumerate() {
            let end = if h + 1 == steps.len() {
                v
            } else {
                let new = *size;
                *size += 1;
                new
            };
            let (first, last) = self.use_edge[t];
            let ids = (0..self.piece.len())
                .map(|i| {
                    if i == first {
                        u
                    } else if i == last {
                        end
                    } else {
                        let new = *size;
                        *size += 1;
                        new
                    }
                })
                .collect();
            copies.push(ids);
            u = end;
        }
    }

    fn candidate(&self, c: usize, left: &[usize], right: &[usize]) -> Option<Matrix> {
        let anchor = usize::from(c != 0);
        let witness = anchor + 1;
        let mut size = witness + 1;
        let mut copies = Vec::new();
        self.arm(&mut copies, &mut size, 0, witness, left);
        self.arm(&mut copies, &mut size, anchor, witness, right);
        let mut h = matrix(size, |i, j| if i == j { 0 } else { self.far });
        h[0][anchor] = c;
        h[anchor][0] = c;
        for vertices in copies {
            for (i, &x) in vertices.iter().enumerate() {
                for (j, &y) in vertices.iter().enumerate() {
                    h[x][y] = self.piece[i][j];
                }
            }
        }
        for i in 0..size {
            for j in 0..i {
                if h[i][j] == self.far
                    && (0..size).any(|k| h[i][k] == self.trigger && h[j][k] == self.trigger)
                {
                    h[i][j] = self.repair;
                    h[j][i] = self.repair;
                }
            }
        }
        if h[0][anchor] != c
            || !(0..size)
                .all(|i| (0..i).all(|j| (0..j).all(|k| self.a.ok(h[i][j], h[j][k], h[i][k]))))
        {
            return None;
        }
        Some(h)
    }

    fn tile(&self, c: usize, a: usize, b: usize, h: &Matrix) -> Tile {
        let end = usize::from(c != 0);
        let offset = end + 1;
        let inside = h[offset..].iter().map(|r| r[offset..].to_vec()).collect();
        let rows = h[offset..]
            .iter()
            .map(|r| {
                (0..25)
                    .map(|slot| {
                        let (p, q) = (slot / 5, slot % 5);
                        if (p, q) == (a, b) || !self.a.ok(c, q, p) {
                            0
                        } else if p == 0 {
                            r[0]
                        } else if q == 0 {
                            r[end]
                        } else if (r[0] == self.trigger && p == self.trigger)
                            || (r[end] == self.trigger && q == self.trigger)
                        {
                            self.repair
                        } else {
                            self.far
                        }
                    })
                    .collect()
            })
            .collect();
        (c, inside, rows)
    }

    fn valid(&mut self, tile: Tile) -> Option<Tile> {
        self.data.tiles.push(tile);
        let valid = self.data.check_tile(5, 0);
        let tile = self.data.tiles.pop().unwrap();
        valid.then_some(tile)
    }

    // Remove the last redundant points first. The first point is the requested witness.
    // This stronger direct witness test reproduces the original numbering and pruning.
    fn prune(&self, tile: Tile) -> Option<Tile> {
        let (c, inside, rows) = tile;
        let covers = |keep: &[usize]| {
            for &i in keep {
                for slot in 0..25 {
                    let edge = rows[i][slot];
                    if edge == 0 {
                        continue;
                    }
                    for &(a, b) in &self.hard[edge] {
                        if (slot / 5, rows[i][c]) == (a, b) || (slot % 5, rows[i][5 * c]) == (a, b)
                        {
                            continue;
                        }
                        if !keep
                            .iter()
                            .any(|&z| (rows[z][slot], inside[z][i]) == (a, b))
                        {
                            return false;
                        }
                    }
                }
                for &j in keep {
                    for &(a, b) in &self.hard[inside[i][j]] {
                        if (rows[i][c], rows[j][c]) == (a, b)
                            || (rows[i][5 * c], rows[j][5 * c]) == (a, b)
                        {
                            continue;
                        }
                        if !keep.iter().any(|&z| (inside[i][z], inside[z][j]) == (a, b)) {
                            return false;
                        }
                    }
                }
            }
            true
        };
        let mut keep: Vec<_> = (0..inside.len()).collect();
        if !covers(&keep) {
            return None;
        }
        for j in (1..inside.len()).rev() {
            let small: Vec<_> = keep.iter().copied().filter(|&i| i != j).collect();
            if covers(&small) {
                keep = small;
            }
        }
        Some((
            c,
            matrix(keep.len(), |i, j| inside[keep[i]][keep[j]]),
            keep.iter().map(|&i| rows[i].clone()).collect(),
        ))
    }

    fn certificate(&mut self) -> Option<Cert> {
        let x = self.trigger;
        let choices = [vec![], vec![x], vec![self.secondary], vec![x, x]];
        let mut tiles = vec![];
        let mut have = BTreeMap::new();
        for c in 0..5 {
            let end = usize::from(c != 0);
            let w = end + 1;
            let mut diagrams = Vec::new();
            for p in &choices {
                for q in &choices {
                    if let Some(h) = self.candidate(c, p, q) {
                        diagrams.push(h);
                    }
                }
            }
            for a in 1..5 {
                for b in a..5 {
                    if !self.a.ok(a, b, c) || self.hard[c].contains(&(a, b)) {
                        continue;
                    }
                    let suitable = diagrams.iter().filter(|h| (h[0][w], h[end][w]) == (a, b));
                    let tile = suitable
                        .filter_map(|h| {
                            let tile = self.tile(c, a, b, h);
                            self.valid(tile).and_then(|t| self.prune(t))
                        })
                        .next()?;
                    have.insert((c, a, b), tiles.len() + 1);
                    tiles.push(tile);
                }
            }
        }
        // Try the five diagonal side labels in lexicographic order.
        let mut growth = None;
        'outer: for n in 1..=2 {
            for chord in 0..5 {
                if (n == 1) != (chord == 0) {
                    continue;
                }
                for code in 0..4usize.pow((5 * n) as u32) {
                    let mut digits = code;
                    let mut rows = vec![vec![0; 25]; n];
                    for row in rows.iter_mut().rev() {
                        for p in (0..5).rev() {
                            row[6 * p] = digits % 4 + 1;
                            digits /= 4;
                        }
                    }
                    let inside = matrix(n, |i, j| if i == j { 0 } else { chord });
                    if let Some(t) = self.valid((0, inside, rows)) {
                        growth = Some(t);
                        break 'outer;
                    }
                }
            }
        }
        tiles.insert(0, growth?);
        let packed = |r: Vec<usize>| {
            r.into_iter()
                .map(|d| (b'0' + d as u8) as char)
                .collect::<String>()
        };
        let tiles = tiles
            .into_iter()
            .map(|(chord, g, r)| PatchTile {
                chord,
                inside: g.into_iter().map(packed).collect(),
                rows: r.into_iter().map(packed).collect(),
            })
            .collect();
        let mut plans = vec![];
        let mut witnessed = vec![];
        for c in 0..5 {
            for &(a, b) in &self.hard[c] {
                witnessed.push(format!("{c}{a}{b}"));
            }
            for a in 1..5 {
                for b in 1..5 {
                    if !self.a.ok(a, b, c) || self.hard[c].contains(&(a, b)) {
                        continue;
                    }
                    let swap = usize::from(a > b);
                    plans.push(vec![
                        c,
                        0,
                        c,
                        a,
                        b,
                        have[&(c, a.min(b), a.max(b))],
                        swap,
                        1 - swap,
                    ]);
                }
            }
        }
        let cert=Cert::Patches{description:"witness bundles: for each demand without a witness, a few new points attached to the pair itself, whose labels to an old point are given by its labels from the two ends (for the pair of a witness, which does not occur, none)".into(),fine:None,seeds:(0..5).map(|c|format!("{c}0{c}")).collect(),witnessed,tiles,plans};
        patches::check(self.a, &cert).then_some(cert)
    }
}

pub fn find(a: &Algebra) -> Option<Cert> {
    if a.k != 5 || a.conv.iter().copied().ne(0..5) {
        return None;
    }
    for far in 1..5 {
        let missing: Vec<_> = (1..5)
            .flat_map(|p| (1..5).map(move |q| (p, q)))
            .filter(|&(p, q)| !a.ok(p, q, far))
            .collect();
        let &[(x, y)] = missing.as_slice() else {
            continue;
        };
        if x != y || x == far {
            continue;
        }
        for repair in 1..5 {
            if repair == x || repair == far {
                continue;
            }
            let s = 10 - far - x - repair;
            for n in 2..=10 {
                for pattern in 0..4 {
                    let m = piece(a, n, x, s, |i, j| {
                        let d = i.abs_diff(j).min(n - i.abs_diff(j));
                        match pattern {
                            0 => d == 1,
                            1 => d >= 2,
                            2 => true,
                            _ => d <= n / 3,
                        }
                    });
                    if let Some(cert) = m
                        .and_then(|m| Bundle::new(a, far, x, repair, s, m))
                        .and_then(|mut b| b.certificate())
                    {
                        return Some(cert);
                    }
                }
            }
        }
    }
    None
}
