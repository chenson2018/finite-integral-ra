//! Ordered SAT instances for the RA79 high-triangle arguments.
//!
//! Clause order affects the solver's choice of refutation. Literal order
//! determines which Lean lemma proves a given premise. Keep both stable
//! when enumerating the large families of triangles and witnesses.
use anyhow::{bail, Result};

mod cycles;
mod hidden;
mod parallel;
pub(crate) mod paths;
mod rectangle;

pub(crate) use cycles::{pentagon, SIDE, TABLES};
pub(crate) use hidden::EXCLUDE_WITNESSES;
pub(super) use rectangle::transfer_goal;

// The four diversity labels, in variable order. The sign encodes converse.
pub(crate) const A: [i32; 4] = [1, -1, 2, -2];
pub(crate) const R: [i32; 2] = [1, -1];
const SIGNS: [(i32, i32); 4] = [(1, 1), (1, -1), (-1, 1), (-1, -1)];

// Forbidden (ij, jk, ik) triples, in lexicographic order relative to A.
pub(crate) const BAD: [(i32, i32, i32); 8] = [
    (1, 1, 1),
    (1, -1, 1),
    (1, -1, -1),
    (-1, 1, 1),
    (-1, 1, -1),
    (-1, -1, -1),
    (2, 2, -2),
    (-2, -2, 2),
];
pub(crate) fn legal(a: i32, b: i32, c: i32) -> bool {
    !BAD.contains(&(a, b, c))
}

type Emit<'a> = &'a mut dyn FnMut(&[i32]);
type Edge = (usize, usize, i32);
type Return = (usize, usize, usize, i32);
pub(super) type Witness = (usize, usize, i32, i32);

/// Build the probes and witnesses. When emitting Lean terms only the
/// geometry is needed, so callers can omit the clause sink.
pub(super) fn build(name: &str, key: &str, emit: Option<Emit>) -> Result<Sample> {
    Ok(match name {
        "nosquare" | "paths" | "lengths" | "islands" => paths::graph(name, key, emit)?,
        "two_trees" => paths::trees(key, emit)?,
        "turns" => parallel::turns(key.parse()?, emit),
        "incoming" => parallel::incoming(emit),
        "six" => {
            if let Some(f) = emit {
                parallel::six(f);
            }
            Sample::default()
        }
        "local" => parallel::local(emit),
        "separated" => parallel::separated(key.parse()?, emit),
        "next_direct" => parallel::next_direct(key.parse::<usize>()? != 0, emit),
        "directed_path11" => cycles::directed(11, emit),
        "certcycle8" => cycles::directed(8, emit),
        "directed_ten" => cycles::directed(10, emit),
        "hex_table" => cycles::table(key, emit)?,
        "hexagon" | "hexextra" | "nohex" => cycles::hexagon(name, key.parse()?, emit),
        "transfer" => rectangle::transfer(key, emit)?,
        "hit" | "sign" | "parallel_target" => rectangle::targets(name, emit),
        "mismatch" => rectangle::mismatch(emit),
        "paired" => rectangle::paired(emit),
        "partner_sign" => rectangle::partner_sign(key.parse()?, emit),
        "unpaired_sign" => rectangle::unpaired_sign(emit),
        "unpaired_path" => rectangle::unpaired_path(key.parse()?, emit),
        "double_miss" => hidden::partners(None, emit),
        "partners" => hidden::partners(Some(key.parse()?), emit),
        "negative" => hidden::negative(emit),
        "positive" | "forced" => hidden::one_way(name == "positive", emit),
        "exclude" => hidden::exclude(emit),
        _ => bail!("unknown RA79 instance {name}"),
    })
}

/// A column is a probe. Each probe also has a row. Additional rows
/// represent ordinary samples and requested triangle witnesses.
#[derive(Clone, Debug, Default)]
pub(crate) struct Sample {
    // 2 = high, -2 = low, 0 = no endpoint hypothesis.
    pub side: Vec<i32>,
    // High and low endpoints, middle probe, and sign (0 if unspecified).
    pub returns: Vec<Return>,
    // Parent, conditional companion, sign.
    pub children: Vec<Edge>,
    pub witnesses: Vec<Witness>,
    pub extra: usize,
    pub overlap: bool,
    pub facts: Vec<Edge>,
    pub copies: Vec<(usize, usize, i32, usize, usize)>,
}

impl Sample {
    fn new(side: &[i32], returns: &[Return], children: &[Edge]) -> Self {
        Self {
            side: side.to_vec(),
            returns: returns.to_vec(),
            children: children.to_vec(),
            ..Self::default()
        }
    }

    fn choose(&mut self, i: usize, side: i32, d: i32) -> usize {
        let j = self.side.len();
        self.side.extend([side, 0]);
        self.children.push((i, j, d));
        self.returns.push(if side == -2 {
            (i, j, j + 1, d)
        } else {
            (j, i, j + 1, -d)
        });
        j
    }

    fn child(&mut self, i: usize, d: i32) -> usize {
        self.choose(i, -self.side[i], d)
    }

    fn children(&mut self, steps: &[(usize, i32)]) {
        for &(i, d) in steps {
            self.child(i, d);
        }
    }

    fn red(&mut self, i: usize, j: usize) {
        self.witnesses.extend(SIGNS.map(|(a, b)| (i, j, a, b)));
    }

    fn grid(&self, extra: usize) -> Grid<'_> {
        let n = self.side.len();
        Grid {
            side: &self.side,
            n,
            rows: n + self.witnesses.len() + extra,
        }
    }

    fn sample(&self, emit: Emit<'_>) -> Grid<'_> {
        self.sample_at(self.side.len(), emit)
    }

    fn sample_at(&self, start: usize, emit: Emit<'_>) -> Grid<'_> {
        let g = self.grid(self.extra);
        g.labels(emit);
        g.triangles(emit);
        for &(h, l, w, d) in &self.returns {
            for (i, j, s) in [(h, l, d), (h, w, 2), (w, l, 2)] {
                g.joint(i, j, s, emit);
            }
            g.marks(w, &self.children, emit);
            if self.overlap {
                g.overlap(h, l, w, emit);
            }
        }
        for (z, &request) in self.witnesses.iter().enumerate() {
            g.witness(start + z, request, &[], emit);
        }
        g
    }
}

#[derive(Clone, Copy)]
struct Grid<'a> {
    side: &'a [i32],
    n: usize,
    rows: usize,
}

pub(crate) fn edge(n: usize) -> impl Fn(usize, usize, i32) -> i32 {
    move |i, j, d| {
        let label = match d {
            1 => 1,
            -1 => 2,
            2 => 3,
            -2 => 4,
            _ => unreachable!("invalid diversity label {d}"),
        };
        (4 * (i * n + j)) as i32 + label
    }
}

fn exactly_one(labels: [i32; 4], emit: Emit<'_>) {
    emit(&labels);
    for (i, &a) in labels.iter().enumerate() {
        for &b in &labels[i + 1..] {
            emit(&[-a, -b]);
        }
    }
}

impl Grid<'_> {
    fn labels(self, emit: Emit<'_>) {
        let e = edge(self.n);
        for i in 0..self.rows {
            for (j, &b) in self.side.iter().enumerate() {
                exactly_one(A.map(|d| e(i, j, d)), emit);
                if b != 0 {
                    emit(&[-e(i, j, -b)]);
                }
                if i == j {
                    emit(&[e(i, j, 2), e(i, j, -2)]);
                }
            }
        }
    }

    fn triangles(self, emit: Emit<'_>) {
        let e = edge(self.n);
        for i in 0..self.rows {
            for j in 0..self.n {
                for k in 0..self.n {
                    for (a, b, c) in BAD {
                        emit(&[-e(i, j, a), -e(j, k, b), -e(i, k, c)]);
                    }
                }
            }
        }
    }

    fn facts(self, facts: &[Edge], emit: Emit<'_>) {
        let e = edge(self.n);
        for &(i, j, d) in facts {
            emit(&[e(i, j, d)]);
        }
    }

    fn inherit(self, i: usize, p: usize, limit: usize, emit: Emit<'_>) {
        let e = edge(self.n);
        for j in 0..limit {
            for d in A {
                emit(&[-e(p, j, d), e(i, j, d)]);
            }
        }
    }

    // A known first leg constrains all subsequent probes.
    fn last(self, i: usize, j: usize, d: i32, emit: Emit<'_>) {
        let e = edge(self.n);
        for (a, b, c) in BAD {
            if a == d {
                for k in 0..self.n {
                    emit(&[-e(j, k, b), -e(i, k, c)]);
                }
            }
        }
    }

    // For joint labels also constrain every incoming row. The original
    // arguments use two orders: interleaved by triangle or grouped by leg.
    fn joint(self, i: usize, j: usize, d: i32, emit: Emit<'_>) {
        let e = edge(self.n);
        for (a, b, c) in BAD {
            if a == d {
                for k in 0..self.n {
                    emit(&[-e(j, k, b), -e(i, k, c)]);
                }
            }
            if b == d && i < self.n {
                for k in 0..self.rows {
                    emit(&[-e(k, i, a), -e(k, j, c)]);
                }
            }
        }
    }

    fn grouped_joint(self, i: usize, j: usize, d: i32, emit: Emit<'_>) {
        self.last(i, j, d, emit);
        let e = edge(self.n);
        for (a, b, c) in BAD {
            if b == d {
                for k in 0..self.rows {
                    emit(&[-e(k, i, a), -e(k, j, c)]);
                }
            }
        }
    }

    fn child_marks(self, w: usize, children: &[Edge], emit: Emit<'_>) {
        let e = edge(self.n);
        for &(i, j, d) in children {
            emit(&[-e(i, w, d), e(j, w, -self.side[j])]);
        }
    }

    fn marks(self, w: usize, children: &[Edge], emit: Emit<'_>) {
        let e = edge(self.n);
        for i in 0..self.rows {
            for (j, &b) in self.side.iter().enumerate() {
                if b != 0 {
                    for d in R {
                        emit(&[-e(i, w, d), -e(i, j, d), e(j, w, -b)]);
                    }
                }
            }
        }
        self.child_marks(w, children, emit);
    }

    fn overlap(self, h: usize, l: usize, w: usize, emit: Emit<'_>) {
        let e = edge(self.n);
        for (a, b, c) in [
            (h, l, w),
            (h, w, l),
            (l, h, w),
            (l, w, h),
            (w, h, l),
            (w, l, h),
        ] {
            for i in 0..self.n {
                for j in 0..self.n {
                    for d in R {
                        emit(&[
                            -e(i, a, d),
                            -e(i, c, -d),
                            -e(j, b, -d),
                            -e(j, c, d),
                            e(i, j, d),
                        ]);
                    }
                }
            }
        }
    }

    fn witness(self, z: usize, (i, j, u, v): Witness, guard: &[i32], emit: Emit<'_>) {
        let e = edge(self.n);
        let mut clause = guard.to_vec();
        for (x, d) in [(i, u), (j, v)] {
            for (a, b, c) in BAD {
                if a == d {
                    for k in 0..self.n {
                        clause.truncate(guard.len());
                        clause.extend([-e(x, k, c), -e(z, k, b)]);
                        emit(&clause);
                    }
                }
            }
        }
    }

    fn reciprocal(self, emit: Emit<'_>) {
        let e = edge(self.n);
        for (i, &a) in self.side.iter().enumerate() {
            for (j, &b) in self.side.iter().enumerate() {
                if a == 2 && b == -2 {
                    emit(&[-e(i, j, -2), e(j, i, 2)]);
                    emit(&[-e(j, i, 2), e(i, j, -2)]);
                }
            }
        }
    }

    fn companions(self, children: &[Edge], emit: Emit<'_>) {
        let e = edge(self.n);
        for &(i, j, d) in children {
            emit(&[-e(i, j, self.side[j])]);
            for k in [i, j] {
                emit(&[-e(i, j, -d), e(k, j + 1, self.side[k])]);
            }
        }
    }
}
