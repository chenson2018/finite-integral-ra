//! Check a ten-point board against all its embedded square frames.
//! A six-point frame leaves four points. The other two anchors may be
//! chosen from these four, or they may still have to be supplied. For
//! each candidate anchor check whether all four points can be assigned
//! compatible profiles simultaneously. Each domain has at most eighteen
//! values: the two unknown labels in 1..4, or equality with an anchor.
use super::frames::*;
use super::local::*;
use super::ordinary::*;
const MAX6: usize = 320;
struct Target {
    domain: [u32; MAX6],
    ids: Vec<[u16; 18]>,
    mask: Vec<[u32; 4]>,
}
struct Query {
    profiles: [usize; 4],
    edges: [[u8; 4]; 4],
}
impl Target {
    fn new(f: &Frame, l: &Local, ids: &[usize]) -> Self {
        let n = f.rows.len();
        let mut t = Self {
            domain: [0; MAX6],
            ids: vec![[ABSENT; 18]; MAX6],
            mask: vec![[0; 4]; (n + 2) * MAX6],
        };
        let mut six = vec![0; n + 2];
        let mut slot = vec![0; n + 2];
        for i in 0..n + 2 {
            if i < n {
                if !l.active.has(i) {
                    continue;
                }
                let code = key(&f.rows[i], 8);
                six[i] = ids[code & 4095];
                slot[i] = code >> 12;
            } else {
                let mut code = 0;
                for k in 0..6 {
                    code |= ((f.base.labels[k][6 + i - n] - 1) as usize) << (2 * k)
                }
                six[i] = ids[code];
                slot[i] = 16 + i - n;
            }
            t.domain[six[i]] |= 1 << slot[i];
            t.ids[six[i]][slot[i]] = i as u16;
        }
        for i in 0..n {
            if !l.active.has(i) {
                continue;
            }
            for j in 0..n {
                for h in Bits(l.masks[i][j] as u16) {
                    t.mask[i * MAX6 + six[j]][h - 1] |= 1 << slot[j];
                }
            }
            for k in 0..2 {
                let h = f.rows[i][6 + k] as usize;
                t.mask[(n + k) * MAX6 + six[i]][h - 1] |= 1 << slot[i];
                t.mask[i * MAX6 + six[n + k]][REV[h] as usize - 1] |= 1 << (16 + k);
            }
        }
        for k in 0..2 {
            let h = f.base.labels[6 + k][7 - k] as usize;
            t.mask[(n + k) * MAX6 + six[n + 1 - k]][h - 1] |= 1 << (17 - k);
        }
        t
    }
    fn fits(&self, q: &Query, remaining: u16, domain: [u32; 4]) -> bool {
        if remaining.count_ones() < 2 {
            return true;
        }
        let i = Bits(remaining)
            .min_by_key(|&k| domain[k].count_ones())
            .unwrap();
        let rest = remaining ^ (1 << i);
        let mut values = domain[i];
        'value: while values != 0 {
            let v = values.trailing_zeros() as usize;
            values &= values - 1;
            let id = self.ids[q.profiles[i]][v] as usize;
            let mut d = [0; 4];
            for j in Bits(rest) {
                d[j] = domain[j] & self.mask[id * MAX6 + q.profiles[j]][q.edges[i][j] as usize - 1];
                if d[j] == 0 {
                    continue 'value;
                }
            }
            if self.fits(q, rest, d) {
                return true;
            }
        }
        false
    }
    fn admit(&self, q: &Query, i: usize, j: usize) -> bool {
        let mut d = q.profiles.map(|k| self.domain[k]);
        if i < 4 {
            d[i] &= 1 << 16
        }
        if j < 4 {
            d[j] &= 1 << 17
        }
        !d.contains(&0) && self.fits(q, 15, d)
    }
}
pub struct Transfers {
    ids: [Vec<usize>; 2],
    targets: [[Vec<Target>; 3]; 2],
}
fn kind(f: &Frame, j: usize) -> usize {
    if f.base.labels[4][j] == 2 {
        0
    } else if f.base.labels[5][j] == 2 {
        1
    } else {
        2
    }
}
impl Transfers {
    pub fn new(frames: &[Frame], locals: &[Local]) -> Self {
        let mut out = Self {
            ids: [vec![usize::MAX; 4096], vec![usize::MAX; 4096]],
            targets: Default::default(),
        };
        for (f, l) in frames.iter().zip(locals) {
            let z = (f.base.labels[0][5] - 3) as usize;
            if out.ids[z][key(&f.rows[0], 6)] == usize::MAX {
                let mut six = f.base;
                six.n = 6;
                for (i, r) in six.rows(None).iter().enumerate() {
                    assert!(i < MAX6);
                    out.ids[z][key(r, 6)] = i;
                }
            }
            if f.root != LIVE {
                continue;
            }
            let k = kind(f, 6) + kind(f, 7) - 1;
            out.targets[z][k].push(Target::new(f, l, &out.ids[z]));
        }
        out
    }
    fn compatible(&self, g: &Board, o: &Map) -> bool {
        let z = g.labels[o[0] as usize][o[5] as usize];
        let which = (z - 3) as usize;
        let (x, y) = (o[4] as usize, o[5] as usize);
        let mut q = Query {
            profiles: [0; 4],
            edges: [[0; 4]; 4],
        };
        let mut present = [0u16; 3];
        for i in 0..4 {
            let p = o[i + 6] as usize;
            let mut pattern = 0;
            for k in 0..6 {
                pattern |= ((g.labels[o[k] as usize][p] - 1) as usize) << (2 * k)
            }
            q.profiles[i] = self.ids[which][pattern];
            for j in 0..4 {
                q.edges[i][j] = g.labels[p][o[j + 6] as usize]
            }
            for k in 0..3 {
                let d = role(k, x, y, z);
                if g.labels[x][p] == d.a && g.labels[y][p] == d.b {
                    present[k] |= 1 << i
                }
            }
        }
        for s in &mut present {
            if *s == 0 {
                *s = 1 << 4
            }
        }
        for (k, (u, v)) in CHOICES.into_iter().enumerate() {
            let targets = &self.targets[which][k];
            for i in Bits(present[u]) {
                for j in Bits(present[v]) {
                    if !targets.iter().any(|t| t.admit(&q, i, j)) {
                        return false;
                    }
                }
            }
        }
        true
    }
    pub fn rejects(&self, f: &Frame, l: &Local) -> Vec<(usize, usize, u8)> {
        let mut out = vec![];
        if f.root != LIVE {
            return out;
        }
        let mut g = f.base;
        for i in 0..l.size {
            if !l.active.has(i) {
                continue;
            }
            g.n = 8;
            g.append(&f.rows[i]);
            for j in 0..=i {
                for h in Bits(l.masks[i][j] as u16) {
                    if i == j && h == 4 {
                        continue;
                    }
                    g.n = 9;
                    let mut r = f.rows[j];
                    r[8] = h as u8;
                    g.append(&r);
                    if cycles(&g, |o| !self.compatible(&g, &o)) {
                        out.push((i, j, h as u8))
                    }
                }
            }
        }
        out
    }
}
