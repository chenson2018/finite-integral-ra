//! Generalise complete game positions to partial edge restrictions.
//!
//! For a move (i,j,a,b), the only unknowns are the labels from each
//! vertex to the witness. Their domains include the identity: this also
//! checks the possibility that an old vertex already pays the demand.
//! Triangle constraints are binary. A copy of an earlier lemma can be
//! used whenever all its old restrictions hold; it then rules out a box
//! of assignments to the witness edges. Propagate and split these small
//! domains to see which restrictions the move actually needs. The Lean
//! elaborator constructs proofs independently from the surviving hints.

use std::collections::HashSet;
use std::fmt::Write;

const N: usize = 12;
const ALL: u8 = 31;
const E: usize = N * (N - 1) / 2;
type Perm = [u8; N];
type Grid = [[u8; N]; N];
type Row = [u8; E];

fn flip(mask: u8) -> u8 {
    (mask & 7) | ((mask & 8) << 1) | ((mask & 16) >> 1)
}
fn put(g: &mut Grid, i: usize, j: usize, m: u8) {
    g[i][j] = m;
    g[j][i] = flip(m);
}
fn pos(i: usize, j: usize) -> usize {
    j * (j - 1) / 2 + i
}
fn flatten(g: &Grid) -> Row {
    let mut r = [ALL; E];
    for j in 1..N {
        for i in 0..j {
            r[pos(i, j)] = g[i][j];
        }
    }
    r
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Reference {
    rule: usize,
    rev: bool,
    map: Perm,
}
struct Rule {
    n: usize,
    row: Row,
    challenge: String,
    deps: Vec<Reference>,
}

// A discrimination tree for previously excluded boxes. Branch on a
// coordinate with many different, almost disjoint restrictions. Missing
// vertices are queried with the full mask, so they match only unused ones.
#[derive(Default)]
struct Index {
    edge: Option<usize>,
    children: Vec<(u8, Box<Index>)>,
    leaf: Vec<usize>,
}
impl Index {
    fn insert(&mut self, rules: &[Rule], id: usize) {
        if let Some(k) = self.edge {
            let m = rules[id].row[k];
            if let Some((_, c)) = self.children.iter_mut().find(|(v, _)| *v == m) {
                c.insert(rules, id);
            } else {
                let mut c = Box::<Index>::default();
                c.leaf.push(id);
                self.children.push((m, c));
            }
            return;
        }
        self.leaf.push(id);
        if self.leaf.len() < 64 || self.leaf.len() % 32 != 0 {
            return;
        }
        let mut best = 0;
        for k in 0..E {
            let mut hist = [0usize; 32];
            for &j in &self.leaf {
                hist[rules[j].row[k] as usize] += 1;
            }
            let mut score = 0;
            for (m, &count) in hist.iter().enumerate() {
                if count == 0 {
                    continue;
                }
                for (l, &weight) in hist[..m].iter().enumerate() {
                    if l & m == 0 {
                        score += count * weight;
                    }
                }
            }
            if score > best {
                best = score;
                self.edge = Some(k);
            }
        }
        if self.edge.is_some() {
            let slots = std::mem::take(&mut self.leaf);
            for j in slots {
                self.insert(rules, j);
            }
        }
    }
    fn lookup(&self, rules: &[Rule], r: &Row) -> Option<usize> {
        if let Some(i) = self.edge {
            for (m, c) in &self.children {
                if m & r[i] == r[i] {
                    if let Some(k) = c.lookup(rules, r) {
                        return Some(k);
                    }
                }
            }
            None
        } else {
            self.leaf.iter().copied().find(|&id| {
                let a = &rules[id].row;
                (0..E).rev().all(|i| r[i] & a[i] == r[i])
            })
        }
    }
}

struct Constraint {
    dep: Reference,
    old: Grid,
    escapes: u64,
    keep: bool,
}
impl Constraint {
    fn new(dep: Reference, rule: &Rule, n: usize) -> Self {
        let mut old = [[ALL; N]; N];
        for j in 1..rule.n {
            for i in 0..j {
                let m = rule.row[pos(i, j)];
                if m != ALL {
                    let (x, y) = (dep.map[i] as usize, dep.map[j] as usize);
                    put(&mut old, x, y, if dep.rev { flip(m) } else { m });
                }
            }
        }
        let mut escapes = 0;
        for (i, row) in old[..n].iter().enumerate() {
            escapes |= u64::from(ALL ^ row[n]) << (5 * i);
        }
        Self {
            dep,
            old,
            escapes,
            keep: true,
        }
    }
}

type Product = [[u8; 32]; 32];

fn domain(values: u64, i: usize) -> u8 {
    ((values >> (5 * i)) as u8) & ALL
}

fn sat(prod: &Product, board: &Grid, n: usize, exclusions: &[u64], mut values: u64) -> bool {
    loop {
        let start = values;
        for i in 0..n {
            let p = domain(values, i);
            if p == 0 {
                return false;
            }
            if p == ALL {
                continue;
            }
            for j in 0..n {
                let h = board[i][j];
                if h == ALL {
                    continue;
                }
                let q = domain(values, j);
                let next = q & prod[h as usize][p as usize];
                if next == 0 {
                    return false;
                }
                values ^= u64::from(q ^ next) << (5 * j);
            }
        }
        for &escape in exclusions {
            let choices = values & escape;
            if choices == 0 {
                return false;
            }
            let shift = choices.trailing_zeros() / 5 * 5;
            if choices >> (shift + 5) == 0 {
                values = (values & !(31u64 << shift)) | choices;
            }
        }
        if start == values {
            break;
        }
    }
    let mut best = 6;
    let mut branches = 0;
    for i in 0..n {
        let p = domain(values, i);
        let size = p.count_ones();
        if size > 1 && size < best {
            best = size;
            branches = u64::from(p) << (5 * i);
        }
    }
    if branches == 0 {
        return true;
    }
    let rest = values ^ branches;
    while branches != 0 {
        let bit = branches & branches.wrapping_neg();
        if sat(prod, board, n, exclusions, rest | bit) {
            return true;
        }
        branches -= bit;
    }
    false
}

struct Problem<'a> {
    prod: &'a Product,
    n: usize,
    x: usize,
    y: usize,
    legal: u8,
    values: u64,
    deps: Vec<Constraint>,
    buffer: Vec<u64>,
}
impl Problem<'_> {
    fn holds(&mut self, board: &Grid) -> bool {
        if board[self.x][self.y] & !self.legal != 0 {
            return false;
        }
        self.buffer.clear();
        'next: for c in &self.deps {
            if !c.keep {
                continue;
            }
            for j in 1..self.n {
                for i in 0..j {
                    if board[i][j] & !c.old[i][j] != 0 {
                        continue 'next;
                    }
                }
            }
            self.buffer.push(c.escapes);
        }
        !sat(self.prod, board, self.n, &self.buffer, self.values)
    }
    fn generalise(mut self, mut g: Grid) -> (Row, Vec<Reference>) {
        assert!(self.holds(&g), "uncovered witness");
        for i in (0..self.n).rev() {
            if i == self.x || i == self.y {
                continue;
            }
            let mut weak = g;
            for j in 0..self.n {
                put(&mut weak, i, j, ALL);
            }
            if self.holds(&weak) {
                g = weak;
            }
        }
        for j in (1..self.n).rev() {
            for i in (0..j).rev() {
                let v = g[i][j];
                if v == ALL {
                    continue;
                }
                put(&mut g, i, j, ALL);
                if !self.holds(&g) {
                    put(&mut g, i, j, v);
                }
            }
        }
        for j in (1..self.n).rev() {
            for i in (0..j).rev() {
                if g[i][j] == ALL {
                    continue;
                }
                for a in 0..5 {
                    let v = g[i][j];
                    if v & (1 << a) != 0 {
                        continue;
                    }
                    put(&mut g, i, j, v | (1 << a));
                    if !self.holds(&g) {
                        put(&mut g, i, j, v);
                    }
                }
            }
        }
        for k in (0..self.deps.len()).rev() {
            self.deps[k].keep = false;
            if !self.holds(&g) {
                self.deps[k].keep = true;
            }
        }
        let used = self
            .deps
            .into_iter()
            .filter(|c| c.keep)
            .map(|c| c.dep)
            .collect();
        (flatten(&g), used)
    }
}
const ID: Perm = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];

pub(super) struct Reducer {
    prod: Product,
    rules: Vec<Rule>,
    aliases: Vec<Reference>,
    index: Index,
}

impl Reducer {
    pub(super) fn new(table: [[u8; 5]; 5]) -> Self {
        let mut prod = [[0; 32]; 32];
        for (h, v) in prod.iter_mut().enumerate() {
            for (a, out) in v.iter_mut().enumerate() {
                for (i, row) in table.iter().enumerate() {
                    for (j, &b) in row.iter().enumerate() {
                        if h >> i & 1 != 0 && a >> j & 1 != 0 {
                            *out |= b;
                        }
                    }
                }
            }
        }
        Self {
            prod,
            rules: vec![],
            aliases: vec![],
            index: Index::default(),
        }
    }
    fn follow(&self, text: &str) -> Reference {
        let i = text.find(['+', '-']).unwrap();
        let mut r = self.aliases[text[..i].parse::<usize>().unwrap()];
        r.rev ^= text.as_bytes()[i] == b'-';
        let order = &text.as_bytes()[i + 1..];
        for v in &mut r.map[..self.rules[r.rule].n] {
            *v = order[*v as usize] - b'a';
        }
        r
    }
    // Try the natural order and the two most common ways to replace
    // one of a frame's last points with the free point.
    fn reuse(&self, n: usize, g: &Grid) -> Option<Reference> {
        let mut map = ID;
        map[n..].fill(0);
        for delta in 1..=3.min(n) {
            map.swap(n - 1, n - delta);
            let mut row = [ALL; E];
            for j in 1..n {
                for i in 0..j {
                    row[pos(i, j)] = g[map[i] as usize][map[j] as usize];
                }
            }
            if let Some(rule) = self.index.lookup(&self.rules, &row) {
                return Some(Reference {
                    rule,
                    map,
                    rev: false,
                });
            }
            map.swap(n - 1, n - delta);
        }
        None
    }
    pub(super) fn push(&mut self, line: &str) {
        let mut words = line.split_ascii_whitespace();
        let id: usize = words.next().unwrap().parse().unwrap();
        assert_eq!(id, self.aliases.len());
        let n: usize = words.next().unwrap().parse().unwrap();
        let code = words.next().unwrap().as_bytes();
        let step = words.next().unwrap();
        let mut g = [[ALL; N]; N];
        for j in 1..n {
            for i in 0..j {
                put(&mut g, i, j, 1 << (code[pos(i, j)] - b'0'));
            }
        }
        if step == "-" && id > 0 {
            let r = self.follow(words.next().unwrap());
            self.aliases.push(r);
            return;
        }
        if let Some(r) = self.reuse(n, &g) {
            self.aliases.push(r);
            return;
        }
        let (row, deps) = if step == "-" {
            assert_eq!(id, 0);
            (flatten(&g), vec![])
        } else {
            let mut seen = HashSet::new();
            let deps = words
                .map(|w| self.follow(w))
                .filter(|r| seen.insert(*r))
                .map(|r| Constraint::new(r, &self.rules[r.rule], n))
                .collect();
            let d = step.as_bytes();
            let x = usize::from(d[0] - 48);
            let y = usize::from(d[1] - 48);
            let a = d[2] - 48;
            let b = d[3] - 48;
            let mut values = (1u64 << (5 * n)) - 1;
            values ^= (31u64 ^ (1 << a)) << (5 * x);
            values ^= (31u64 ^ (1 << b)) << (5 * y);
            let mut legal = 0;
            for h in 0..5 {
                if self.prod[1 << h][1 << a] & (1 << b) != 0 {
                    legal |= 1 << h;
                }
            }
            Problem {
                prod: &self.prod,
                n,
                x,
                y,
                legal,
                values,
                deps,
                buffer: Vec::new(),
            }
            .generalise(g)
        };
        let rule = self.rules.len();
        self.rules.push(Rule {
            row,
            n,
            challenge: step.to_owned(),
            deps,
        });
        self.index.insert(&self.rules, rule);
        self.aliases.push(Reference {
            rule,
            rev: false,
            map: ID,
        });
    }

    pub(super) fn finish(self) -> Vec<String> {
        let mut used = vec![false; self.rules.len()];
        used[self.aliases.last().unwrap().rule] = true;
        for i in (0..used.len()).rev() {
            if used[i] {
                for r in &self.rules[i].deps {
                    used[r.rule] = true;
                }
            }
        }
        let mut outputs = Vec::new();
        let mut index = vec![0; used.len()];
        for (i, r) in self.rules.iter().enumerate() {
            if !used[i] {
                continue;
            }
            index[i] = outputs.len();
            let mut s = format!("{} ", r.n);
            for &m in &r.row[..pos(0, r.n)] {
                let c = (64 + m) as char;
                if c == '\\' {
                    s.push(c);
                }
                s.push(c);
            }
            write!(s, " {}", r.challenge).unwrap();
            for d in &r.deps {
                write!(s, " {}{}", index[d.rule], if d.rev { '-' } else { '+' }).unwrap();
                for &x in &d.map[..self.rules[d.rule].n] {
                    s.push((b'a' + x) as char);
                }
            }
            outputs.push(s);
        }
        outputs
    }
}
