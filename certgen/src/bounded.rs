//! Certificates of the kind `bounded`: a proof that an algebra has no representation because
//! every representation is small and of a known shape, which is reduced to finitely many finite
//! *boards*, each refuted by a recorded propositional proof.
//!
//! The reduction itself is a theory file for the algebra (`Solution/Theory/Bounded2963.lean` for
//! the algebra number 2963 of type ⟨1, 4, 0⟩), which leaves finite checks as hypotheses. The
//! data of these checks is stored in a file `catalog.bounded/S<s>N<n>/<index>.json` next to
//! `catalog.json`, named by the search `bounded S<s>N<n>/<index>` of the field `search` of the
//! algebra (see `slow.rs`); the certificate in the catalog is `{"data": "S<s>N<n>/<index>"}`.
//! The data file has:
//!
//! * `theory`, the namespace of the theory file, and `code`, the mask of the cycles of the
//!   algebra that the theory is about;
//! * `census`: for `k` from 1 on, the list of graphs on `k` vertices of the census of
//!   `Solution/Theory/FarGraphs.lean`, as numbers in hexadecimal (bit `10 * u + v` for the edge
//!   `v < u`). The certificates that the census is complete are computed here: for each graph
//!   of the census on `k` vertices and each set of neighbours of a new vertex, a triangle, a
//!   vertex with four neighbours or an isomorphism onto a graph of the census on `k + 1`
//!   vertices.
//! * `types`: for each of the three ways to colour the edges between four neighbours of a point,
//!   the `words` of the types of points over the frame of the point and its neighbours (numbers in
//!   base 5), the `tables` of types and the `script` that refutes them
//!   (`Solution/Theory/StarTypes.lean`): `{"step": table, "keep": mask, "next": script}`,
//!   `{"dead": type}` or `{"branch": [p, q, a, b, c], "cases": [[type, script], ...]}`.
//! * `sizes`: the numbers of far points `[f, strong]` to exclude, where `strong` means that
//!   every point is assumed to have the largest number of far points;
//! * `leaves`: charts `[f, j, p, q]` excluded because the vertices `p` of the graph `j` of the
//!   census on `f` vertices have the single neighbours `q`;
//! * `boards`: for each chart `f_j` refuted by a board, the board (`n` names, the allowed atoms
//!   `cells` and the stars `stars` in hexadecimal), its frame (the far neighbours of the far
//!   points in `counts`, `first`, `second`, the tag of each name in `tags`, the first name of the
//!   outside neighbours of each far point in `offsets`, and the pentagon `hints` of the cells
//!   that have one, as `cell:hint`), and the propositional proof: `rows`, of which the first
//!   `inputs` are input clauses `rule args : literals / expiry` and the others learned clauses
//!   `literals / expiry`. A literal is `2 * v + s`, `s = 1` for a negative literal, where the
//!   variable `v = 5 * (x * n + y) + c` with `x < y` says that the names `x`, `y` have the atom
//!   `c`; the rules are `c` (cover), `d` (distinct), `t` (triangle), `n` (named) and `w`
//!   (witness). The expiry of a row is the last epoch of `epoch` rows in which it is used.
//!
//! No unit propagation is stored: for each learned clause, the clauses that make it follow by
//! unit propagation are found here by watched literals over the rows that have not expired, and
//! the Lean files list them (`Solution/Theory/Bounded.lean`). The data was converted from the
//! certificates of another agent of this project, which were found with a SAT solver.

use crate::catalog::{Algebra, Cert};
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::PathBuf;

/// The data of a certificate of the kind `bounded`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Data {
    pub theory: String,
    pub code: String,
    pub census: Vec<Vec<String>>,
    #[serde(default)]
    pub census_parts: usize,
    #[serde(default)]
    pub sizes: Vec<(usize, bool)>,
    #[serde(default)]
    pub types: Vec<TypeCase>,
    #[serde(default)]
    pub leaves: Vec<(usize, usize, Vec<usize>, Vec<usize>)>,
    pub boards: Vec<BoardData>,
}

/// The types of points over the frame of a point with four neighbours, for one colouring.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TypeCase {
    pub types: usize,
    pub words: Vec<usize>,
    pub tables: BTreeMap<String, Vec<String>>,
    pub script: Script,
}

/// A script of `Solution/Theory/StarTypes.lean`.
#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum Script {
    Step { step: String, keep: String, next: Box<Script> },
    Dead { dead: usize },
    Branch { branch: Vec<usize>, cases: Vec<(usize, Script)> },
}

/// A board with its frame and its propositional proof. The `frame` is `pentagon` (the default,
/// `Solution/Theory/FarFrames.lean`, with `counts`, `first`, `second`, `tags`, `offsets` and
/// `hints`), `sketch` (`Solution/Theory/Bounded2997/Sketch.lean`: the `graph` of the chart, `tags`
/// and `offsets`) or `shared` (`Solution/Theory/Bounded2997/SharedBoard.lean`: the `graph`, the
/// `pairs` of far points with a shared outside neighbour as two lists, and the `tags` of the
/// names, `r`, `n<i>`, `f<i>`, `j<s>`, `p<i>.<j>`; or, with `patterns`, a board refuted for the
/// representations recoloured by `s` with the profile `m` of
/// `Solution/Theory/Bounded2997/SharedProfile.lean`, one `[m, s, tags]` for each). A `name`
/// replaces `<far>_<index>` in the names of the modules.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BoardData {
    #[serde(default)]
    pub name: Option<String>,
    #[serde(default)]
    pub frame: Option<String>,
    pub far: usize,
    pub index: usize,
    pub n: usize,
    pub cells: String,
    pub stars: String,
    #[serde(default)]
    pub counts: Vec<usize>,
    #[serde(default)]
    pub first: Vec<usize>,
    #[serde(default)]
    pub second: Vec<usize>,
    #[serde(default)]
    pub graph: Option<String>,
    #[serde(default)]
    pub pairs: Option<(Vec<usize>, Vec<usize>)>,
    #[serde(default)]
    pub patterns: Vec<(usize, bool, String)>,
    pub tags: String,
    #[serde(default)]
    pub offsets: Vec<usize>,
    #[serde(default)]
    pub hints: String,
    pub epoch: usize,
    pub inputs: usize,
    pub rows: Vec<String>,
}

/// The data file of a certificate.
pub fn path(name: &str) -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/catalog.bounded")).join(format!("{name}.json"))
}

/// Read the data of a certificate.
pub fn load(name: &str) -> Data {
    let file = path(name);
    let text = std::fs::read_to_string(&file).unwrap_or_else(|e| panic!("cannot read {}: {e}", file.display()));
    serde_json::from_str(&text).unwrap_or_else(|e| panic!("cannot parse {}: {e}", file.display()))
}

/// The certificate of the search `bounded <name>`: the data must be about this algebra, and every
/// proof of a board must replay.
pub fn find(alg: &Algebra, name: &str, mask: &str) -> Option<Cert> {
    let data = load(name);
    assert_eq!(alg.k, 5, "a bounded certificate is for an algebra with five atoms");
    if data.code != mask {
        return None;
    }
    for b in &data.boards {
        let (rows, hints) = proof(b);
        eprintln!(
            "board {}_{}: {} names, {} rows, {} learned, {} hints",
            b.far,
            b.index,
            b.n,
            rows.len(),
            hints.len(),
            hints.iter().map(|h| h.len()).sum::<usize>()
        );
    }
    census_traces(&data.census);
    Some(Cert::Bounded { data: name.to_string() })
}

// -------------------------------------------------------------------------------------------
// Numbers

/// The digits in base `2 ^ 64` of a number in hexadecimal, least significant first.
fn hex_words(hex: &str) -> Vec<u64> {
    let digits = hex.strip_prefix("0x").unwrap_or(hex);
    let bytes: Vec<u8> = digits.bytes().rev().collect();
    let mut words = Vec::new();
    for chunk in bytes.chunks(16) {
        let s: String = chunk.iter().rev().map(|&c| c as char).collect();
        words.push(u64::from_str_radix(&s, 16).unwrap_or_else(|_| panic!("bad number {hex}")));
    }
    while words.len() > 1 && *words.last().unwrap() == 0 {
        words.pop();
    }
    words
}

/// A number given by its digits in base `2 ^ 64`, as a Lean term on one line: a literal when it
/// is short, `(words [...])` otherwise (lines are broken by `wrap_long`).
fn big(words: &[u64]) -> String {
    let mut words = words.to_vec();
    while words.len() > 1 && *words.last().unwrap() == 0 {
        words.pop();
    }
    if words.len() <= 4 {
        let mut s = format!("{:x}", words.last().unwrap());
        for w in words.iter().rev().skip(1) {
            write!(s, "{w:016x}").unwrap();
        }
        return format!("0x{s}");
    }
    let items: Vec<String> = words.iter().map(|w| format!("0x{w:x}")).collect();
    format!("(words [{}])", items.join(", "))
}

/// A number with the bits `bits`.
fn bits_words(bits: &[usize]) -> Vec<u64> {
    let top = bits.iter().max().map_or(0, |&b| b / 64 + 1);
    let mut words = vec![0u64; top.max(1)];
    for &b in bits {
        words[b / 64] |= 1 << (b % 64);
    }
    words
}

/// A list of terms as a binary tree `Bank`, read by the bits of the index from the lowest: the
/// even positions on the left. Subtrees of at least `split` leaves are definitions of their own,
/// named `name_<i>`, which are pushed to `defs` with the type `ty`. All on one line each.
fn bank(items: &[String], name: &str, ty: &str, defs: &mut Vec<String>, split: usize) -> String {
    fn tree(items: &[String], name: &str, ty: &str, defs: &mut Vec<String>, split: usize) -> String {
        if items.len() == 1 {
            return format!("(.leaf {})", items[0]);
        }
        let even: Vec<String> = items.iter().step_by(2).cloned().collect();
        let odd: Vec<String> = items.iter().skip(1).step_by(2).cloned().collect();
        let left = tree(&even, name, ty, defs, split);
        let right = tree(&odd, name, ty, defs, split);
        if items.len() >= split {
            let sub = format!("{name}_{}", defs.len());
            defs.push(format!("/-- A part of `{name}`. -/\ndef {sub} : Bank {ty} :=\n  .fork {left} {right}\n"));
            sub
        } else {
            format!("(.fork {left} {right})")
        }
    }
    assert!(!items.is_empty());
    tree(items, name, ty, defs, split)
}

/// Break the lines of a text that are longer than 100 characters at spaces, with the
/// continuation lines indented by four more spaces than the line: preferably before a `(` or
/// after a comma.
pub(crate) fn wrap_long(text: &str) -> String {
    let mut out: Vec<String> = Vec::new();
    for line in text.lines() {
        if line.chars().count() <= 100 {
            out.push(line.to_string());
            continue;
        }
        let indent: String = line.chars().take_while(|c| *c == ' ').collect();
        let cont = format!("{indent}    ");
        let mut rest: Vec<char> = line.chars().collect();
        let mut prefix = String::new();
        loop {
            if prefix.chars().count() + rest.len() <= 100 {
                out.push(format!("{prefix}{}", rest.iter().collect::<String>()));
                break;
            }
            let room = 100 - prefix.chars().count();
            let start = rest.iter().take_while(|c| **c == ' ').count();
            let spaces: Vec<usize> = (start + 1..room.min(rest.len())).filter(|&i| rest[i] == ' ').collect();
            let cut = spaces
                .iter()
                .rev()
                .find(|&&i| rest.get(i + 1) == Some(&'('))
                .or_else(|| spaces.iter().rev().find(|&&i| rest[i - 1] == ','))
                .or_else(|| spaces.last())
                .copied()
                .unwrap_or_else(|| panic!("a token is too long: {}", rest.iter().collect::<String>()));
            out.push(format!("{prefix}{}", rest[..cut].iter().collect::<String>()));
            rest = rest[cut + 1..].to_vec();
            prefix = cont.clone();
        }
    }
    let mut text = out.join("\n");
    text.push('\n');
    text
}

// -------------------------------------------------------------------------------------------
// The census

/// The edge `{u, v}` of a graph.
fn edge(g: u128, u: usize, v: usize) -> bool {
    g >> (10 * u.max(v) + u.min(v)) & 1 == 1
}

/// The certificate of `Bounded.branchCheck` for the graph `g` on `n` vertices with a new vertex
/// with the neighbours `m`, against the census `next` of graphs on `n + 1` vertices.
fn branch_cert(g: u128, n: usize, m: usize, next: &[u128]) -> u64 {
    let e = |u: usize, v: usize| -> bool {
        if u == n {
            m >> v & 1 == 1
        } else if v == n {
            m >> u & 1 == 1
        } else {
            edge(g, u, v)
        }
    };
    let digits = |d: &[usize]| d.iter().enumerate().fold(0u64, |acc, (i, &x)| acc | (x as u64) << (4 * i));
    for a in 0..=n {
        for b in a + 1..=n {
            for c in b + 1..=n {
                if e(a, b) && e(b, c) && e(a, c) {
                    return 16 * digits(&[a, b, c]);
                }
            }
        }
    }
    for a in 0..=n {
        let nb: Vec<usize> = (0..=n).filter(|&b| b != a && e(a, b)).collect();
        if nb.len() >= 4 {
            return 1 + 16 * digits(&[a, nb[0], nb[1], nb[2], nb[3]]);
        }
    }
    let deg = |f: &dyn Fn(usize, usize) -> bool, u: usize| (0..=n).filter(|&v| v != u && f(u, v)).count();
    let mut own: Vec<usize> = (0..=n).map(|u| deg(&e, u)).collect();
    own.sort();
    for (j, &h) in next.iter().enumerate() {
        let he = |u: usize, v: usize| u != v && edge(h, u, v);
        let mut theirs: Vec<usize> = (0..=n).map(|u| deg(&he, u)).collect();
        theirs.sort();
        if theirs != own {
            continue;
        }
        // an injective map p of the vertices of h to those of the extension with
        // edge(h, u, w) == e(p u, p w)
        let mut p = vec![usize::MAX; n + 1];
        let mut used = vec![false; n + 1];
        fn extend(
            u: usize,
            n: usize,
            p: &mut Vec<usize>,
            used: &mut Vec<bool>,
            he: &dyn Fn(usize, usize) -> bool,
            e: &dyn Fn(usize, usize) -> bool,
        ) -> bool {
            if u > n {
                return true;
            }
            for x in 0..=n {
                if used[x] {
                    continue;
                }
                if (0..u).all(|w| he(u, w) == (x != p[w] && e(x, p[w]))) {
                    p[u] = x;
                    used[x] = true;
                    if extend(u + 1, n, p, used, he, e) {
                        return true;
                    }
                    used[x] = false;
                }
            }
            false
        }
        if extend(0, n, &mut p, &mut used, &he, &e) {
            assert!(j < 1 << 16);
            return 2 + 16 * digits(&p) + ((j as u64) << 48);
        }
    }
    panic!("the census on {} vertices misses an extension", n + 1);
}

/// The graphs of the census, and for each level from 2 on the certificates of each graph of the
/// level below and each set of neighbours of the new vertex.
fn census_traces(census: &[Vec<String>]) -> Vec<Vec<Vec<u64>>> {
    let graphs: Vec<Vec<u128>> = census
        .iter()
        .map(|level| level.iter().map(|g| u128::from_str_radix(g.trim_start_matches("0x"), 16).unwrap()).collect())
        .collect();
    assert_eq!(graphs[0], vec![0], "the census on one vertex is not the single vertex");
    let mut traces = vec![vec![vec![2u64]]];
    for k in 1..graphs.len() {
        // level k has graphs on k + 1 vertices, from those on k vertices
        let level: Vec<Vec<u64>> = graphs[k - 1]
            .iter()
            .map(|&g| (0..1usize << k).map(|m| branch_cert(g, k, m, &graphs[k])).collect())
            .collect();
        traces.push(level);
    }
    traces
}

// -------------------------------------------------------------------------------------------
// Propositional proofs

/// A row of a proof: the rule of an input clause, the literals and the expiry.
struct Row {
    rule: Option<(String, Vec<usize>)>,
    lits: Vec<usize>,
    expiry: usize,
}

fn parse_rows(b: &BoardData) -> Vec<Row> {
    b.rows
        .iter()
        .enumerate()
        .map(|(i, text)| {
            let (main, expiry) = text.rsplit_once(" / ").unwrap_or_else(|| panic!("bad row {text}"));
            let expiry: usize = expiry.parse().unwrap();
            let (rule, lits) = match main.split_once(" : ") {
                Some((rule, lits)) => {
                    let mut words = rule.split_whitespace();
                    let name = words.next().unwrap().to_string();
                    (Some((name, words.map(|x| x.parse().unwrap()).collect())), lits)
                }
                None => (None, main),
            };
            assert_eq!(rule.is_some(), i < b.inputs, "row {i} of board {}_{}", b.far, b.index);
            let lits: Vec<usize> = lits.split_whitespace().map(|x| x.parse().unwrap()).collect();
            assert!(lits.iter().all(|&l| l > 0), "the literal 0 cannot be packed");
            Row { rule, lits, expiry }
        })
        .collect()
}

/// The assignment of the variables during the unit propagation of one learned row: the row
/// number `tag` marks the variables that are set, with their literal and the row that set them.
struct Trail {
    stamp: Vec<usize>,
    value: Vec<usize>,
    reason: Vec<usize>,
    lits: Vec<usize>,
}

impl Trail {
    /// Set the literal `lit` true by the row `r`; false when it is already false.
    fn enqueue(&mut self, tag: usize, lit: usize, r: usize) -> bool {
        let v = lit / 2;
        if self.stamp[v] == tag {
            return self.value[v] == lit;
        }
        self.stamp[v] = tag;
        self.value[v] = lit;
        self.reason[v] = r;
        self.lits.push(lit);
        true
    }

    /// The literal is false.
    fn is_false(&self, tag: usize, lit: usize) -> bool {
        self.stamp[lit / 2] == tag && self.value[lit / 2] != lit
    }

    /// The literal is true.
    fn is_true(&self, tag: usize, lit: usize) -> bool {
        self.stamp[lit / 2] == tag && self.value[lit / 2] == lit
    }
}

/// The hints of the learned rows: for each, the earlier rows that make it follow by unit
/// propagation, in order, the last one false. Watched literals over the rows that have not
/// expired, as in the reconstruction of the original certificates.
fn proof(b: &BoardData) -> (Vec<Row>, Vec<Vec<usize>>) {
    let mut rows = parse_rows(b);
    let n = rows.len();
    let top = rows.iter().flat_map(|r| r.lits.iter()).max().copied().unwrap_or(0) + 2;
    let vars = top / 2 + 1;
    let mut watch: Vec<Vec<usize>> = vec![Vec::new(); 2 * vars + 2];
    let mut units: Vec<usize> = Vec::new();
    let mut trail = Trail { stamp: vec![0; vars + 1], value: vec![0; vars + 1], reason: vec![0; vars + 1], lits: Vec::new() };
    let mut touched = vec![0usize; 2 * vars + 2];
    let mut hints: Vec<Vec<usize>> = Vec::new();
    // the literals of the rows in the order that the watches rearrange
    let mut order: Vec<Vec<usize>> = rows.iter().map(|r| r.lits.clone()).collect();
    for i in 0..n {
        let tag = i + 1;
        let epoch = if b.epoch > 0 { i / b.epoch } else { 0 };
        if rows[i].rule.is_none() {
            trail.lits.clear();
            let mut conflict = n;
            for &lit in &rows[i].lits {
                assert!(trail.enqueue(tag, lit ^ 1, n), "a learned clause has opposite literals");
            }
            for &u in &units {
                if rows[u].expiry >= epoch && !trail.enqueue(tag, order[u][0], u) {
                    conflict = u;
                    break;
                }
            }
            let mut at = 0;
            while conflict == n && at < trail.lits.len() {
                let bad = trail.lits[at] ^ 1;
                at += 1;
                let list = std::mem::take(&mut watch[bad]);
                let mut kept = Vec::with_capacity(list.len());
                let mut pos = 0;
                while pos < list.len() {
                    let id = list[pos];
                    pos += 1;
                    if rows[id].expiry < epoch {
                        continue;
                    }
                    if order[id][1] != bad {
                        order[id].swap(0, 1);
                    }
                    let keep = order[id][0];
                    if trail.is_true(tag, keep) {
                        kept.push(id);
                        continue;
                    }
                    let len = order[id].len();
                    let mut k = 2;
                    while k < len && trail.is_false(tag, order[id][k]) {
                        k += 1;
                    }
                    if k < len {
                        order[id].swap(1, k);
                        let w = order[id][1];
                        watch[w].push(id);
                        continue;
                    }
                    kept.push(id);
                    if !trail.enqueue(tag, keep, id) {
                        conflict = id;
                        kept.extend_from_slice(&list[pos..]);
                        break;
                    }
                }
                let rest = std::mem::take(&mut watch[bad]);
                kept.extend(rest);
                watch[bad] = kept;
            }
            assert!(conflict < n, "row {i} of board {}_{} does not follow by unit propagation", b.far, b.index);
            for &lit in &order[conflict] {
                touched[lit ^ 1] = tag;
            }
            let mut used: Vec<usize> = Vec::new();
            for &lit in trail.lits.iter().rev() {
                let r = trail.reason[lit / 2];
                if r == n || touched[lit] != tag {
                    continue;
                }
                used.push(r);
                for &l in &order[r] {
                    if l != lit {
                        touched[l ^ 1] = tag;
                    }
                }
            }
            used.reverse();
            used.push(conflict);
            hints.push(used);
        }
        let len = rows[i].lits.len();
        if len == 1 {
            units.push(i);
        }
        if len >= 2 {
            for k in 0..2 {
                let w = order[i][k];
                watch[w].push(i);
            }
        }
    }
    assert!(rows.last().is_some_and(|r| r.lits.is_empty()), "the last row is not the empty clause");
    for r in rows.iter_mut() {
        r.lits.sort();
    }
    (rows, hints)
}

// -------------------------------------------------------------------------------------------
// Lean files

/// The number of hints that one theorem checks, and of input rows (which cost about ten hints
/// each).
const PART_BUDGET: usize = 40000;
const INPUT_COST: usize = 10;

/// The number of bits of `x`.
fn width(x: usize) -> usize {
    (usize::BITS - x.leading_zeros()) as usize
}

/// The packed fields of `w` bits of the numbers `xs`, lowest first.
fn pack(xs: &[usize], w: usize) -> Vec<u64> {
    let mut bits: Vec<usize> = Vec::new();
    for (j, &x) in xs.iter().enumerate() {
        for t in 0..w {
            if x >> t & 1 == 1 {
                bits.push(j * w + t);
            }
        }
    }
    bits_words(&bits)
}

/// A Lean rule of `Bounded.Rule`.
fn rule_term(rule: &(String, Vec<usize>)) -> String {
    let (name, args) = rule;
    let ctor = match name.as_str() {
        "c" => "cover",
        "d" => "distinct",
        "t" => "triangle",
        "n" => "named",
        "w" => "witness",
        _ => panic!("unknown rule {name}"),
    };
    let args: Vec<String> = args.iter().map(|x| x.to_string()).collect();
    format!("(.{ctor} {})", args.join(" "))
}

/// The tag of a name, as a Lean term of `Bounded.Tag`.
fn tag_term(tag: &str) -> String {
    if tag == "r" {
        ".root".to_string()
    } else if let Some(i) = tag.strip_prefix('n') {
        format!("(.near {i})")
    } else if let Some(i) = tag.strip_prefix('f') {
        format!("(.far {i})")
    } else if let Some(rest) = tag.strip_prefix('o') {
        let (i, j) = rest.split_once('.').unwrap();
        format!("(.outside {i} {j})")
    } else {
        panic!("bad tag {tag}")
    }
}

const HEADER: &str = "/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module
";

/// The module of the census.
fn census_file(own: &str, ns: &str, name: &str, census: &[Vec<String>]) -> String {
    let traces = census_traces(census);
    let mut text = format!(
        "{HEADER}
public import Solution.Theory.FarGraphs

/-!
# The census of far graphs for {name}

The graphs on `k` vertices with `GraphLaws` (`Solution.Theory.FarGraphs`), up to isomorphism, for
`k` from 1 to {}: `graphs<k>` lists them and `census<k>` proves that the list is complete, by the
certificates `pages<k>` of each graph on `k - 1` vertices and each set of neighbours of a new
vertex.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded
",
        census.len()
    );
    let _ = own;
    for (k, level) in census.iter().enumerate() {
        let size = k + 1;
        let mut defs = Vec::new();
        let items: Vec<String> = level.iter().map(|g| g.clone()).collect();
        let tree = bank(&items, &format!("graphs{size}"), "ℕ", &mut defs, 64);
        for d in defs {
            write!(text, "\n{d}").unwrap();
        }
        write!(
            text,
            "
/-- The graphs on {size} vertices. -/
def graphs{size} : Bank ℕ :=
  {}
",
            &tree
        )
        .unwrap();
        if size == 1 {
            write!(
                text,
                "
/-- The census on one vertex. -/
theorem census1 : Universal graphs1 1 1 :=
  Universal.grow universal_zero (fun _ _ => 2) (fun i hi => by
    obtain rfl : i = 0 := by omega
    decide +kernel)
"
            )
            .unwrap();
            continue;
        }
        let mut defs = Vec::new();
        let pages: Vec<String> = traces[k]
            .iter()
            .map(|certs| {
                let items: Vec<String> = certs.iter().map(|c| format!("0x{c:x}")).collect();
                format!("[{}]", items.join(", "))
            })
            .collect();
        let tree = bank(&pages, &format!("pages{size}"), "(List ℕ)", &mut defs, 2);
        for d in defs {
            write!(text, "\n{}", (&d)).unwrap();
        }
        let prev = census[k - 1].len();
        write!(
            text,
            "
/-- The certificates of the extensions of the graphs on {} vertices. -/
def pages{size} : Bank (List ℕ) :=
  {}

/-- The certificates of the extensions of the graphs on {} vertices are correct. -/
theorem pages{size}_ok : ∀ i, i < {prev} → allN (2 ^ {}) (fun m =>
    branchCheck graphs{size} {} {} (graphs{}.read i) m ((pages{size}.read i).getD m 0)) = true := by
  decide +kernel

/-- The census on {size} vertices. -/
theorem census{size} : Universal graphs{size} {} {size} :=
  Universal.grow census{} (fun i m => (pages{size}.read i).getD m 0) pages{size}_ok
",
            size - 1,
            (&&tree),
            size - 1,
            size - 1,
            level.len(),
            size - 1,
            size - 1,
            level.len(),
            size - 1
        )
        .unwrap();
    }
    write!(text, "\nend {ns}\n").unwrap();
    text
}

/// The Lean term of a script.
fn script_term(s: &Script, case: usize, indent: &str) -> String {
    let deeper = format!("{indent}  ");
    match s {
        Script::Dead { dead } => format!("(.dead {dead})"),
        Script::Step { step, keep, next } => {
            format!("(.step table{case}_{} {keep}\n{deeper}{})", &step[1..], script_term(next, case, &deeper))
        }
        Script::Branch { branch, cases } => {
            let items: Vec<String> = cases
                .iter()
                .map(|(t, s)| format!("({t},\n{deeper}  {})", script_term(s, case, &format!("{deeper}  "))))
                .collect();
            let args: Vec<String> = branch.iter().map(|x| x.to_string()).collect();
            format!("(.branch {}\n{deeper}[{}])", args.join(" "), items.join(&format!(",\n{deeper} ")))
        }
    }
}

/// The module of the types of points over a point with four neighbours.
fn types_file(ns: &str, name: &str, theory: &str, types: &[TypeCase]) -> String {
    let mut text = format!(
        "{HEADER}
public import Solution.Theory.{theory}

/-!
# A point of {name} has no four neighbours

For each of the three ways to colour the edges between four neighbours of a point, the types of
points over the frame of the point and its neighbours (`Solution.Theory.StarTypes`) lead to a
contradiction.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded {theory}
"
    );
    for (case, t) in types.iter().enumerate() {
        let m = t.types;
        assert_eq!(t.words.len(), m);
        let words: Vec<String> = t.words.iter().map(|w| w.to_string()).collect();
        // `pick`: the number of each word, at the position of the word
        let mut fields = vec!["0".to_string(); 3125];
        for (p, &w) in t.words.iter().enumerate() {
            assert!(w < 3125);
            fields[w] = p.to_string();
        }
        let mut defs = Vec::new();
        let wtree = bank(&words, &format!("words{case}"), "ℕ", &mut defs, 64);
        let ptree = bank(&fields, &format!("picks{case}"), "ℕ", &mut defs, 256);
        let mut ttrees = Vec::new();
        for (tname, rows) in &t.tables {
            assert_eq!(rows.len(), 5 * m, "table {tname} of colouring {case}");
            ttrees.push((tname.clone(), bank(rows, &format!("table{case}_{}", &tname[1..]), "ℕ", &mut defs, 64)));
        }
        for d in defs {
            write!(text, "\n{d}").unwrap();
        }
        write!(
            text,
            "
/-- The words of the types of colouring {case}, as numbers in base 5. -/
def words{case} : Bank ℕ :=
  {wtree}

/-- The number of each word of a type of colouring {case}, at the position of the word. -/
def picks{case} : Bank ℕ :=
  {ptree}
"
        )
        .unwrap();
        for (tname, tree) in ttrees {
            write!(
                text,
                "
/-- The table `{tname}` of colouring {case}. -/
def table{case}_{} : Rows :=
  {tree}
",
                &tname[1..]
            )
            .unwrap();
        }
        write!(
            text,
            "
/-- The script of colouring {case}. -/
def script{case} : TypeScript :=
  {}

/-- A point with four neighbours coloured as in `fourShape {case}` is impossible. -/
theorem four{case} {{X : Type}} (R : C.Rep X) (sym : ∀ x y, R.L x y = R.L y x)
    (B : FourFrame R 3 (fourShape {case})) : False :=
  false_of_fourFrame R rfl sym (by decide) B {m} (fun w => picks{case}.read (wordIndex w))
    (fun p => decode (words{case}.read p)) table{case}_0 script{case}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
",
            script_term(&t.script, case, "  ")
        )
        .unwrap();
    }
    write!(
        text,
        "
/-- No point has four neighbours. -/
theorem four : FourExcluded := by
  intro t X R sym B
  match t with
  | 0 => exact four0 R sym B
  | 1 => exact four1 R sym B
  | 2 => exact four2 R sym B

end {ns}
"
    )
    .unwrap();
    text
}

/// The modules of a board: the proof, in parts, and the frame.
fn board_files(module: &str, ns: &str, name: &str, theory: &str, b: &BoardData) -> Vec<(String, String)> {
    let (rows, hints) = proof(b);
    let tagname = b.name.clone().unwrap_or_else(|| format!("{}_{}", b.far, b.index));
    let maxlit = rows.iter().flat_map(|r| r.lits.iter()).max().copied().unwrap_or(1);
    let wl = width(maxlit);
    let mut learned = 0;
    let mut dist: Vec<Vec<usize>> = Vec::new();
    for (i, r) in rows.iter().enumerate() {
        if r.rule.is_none() {
            dist.push(hints[learned].iter().map(|&h| i - h).collect());
            learned += 1;
        }
    }
    let maxd = dist.iter().flat_map(|d| d.iter()).max().copied().unwrap_or(1);
    let wh = width(maxd);
    // split the rows into parts
    let mut parts: Vec<(usize, usize)> = Vec::new();
    let (mut start, mut cost, mut li) = (0, 0, 0);
    for (i, r) in rows.iter().enumerate() {
        cost += match r.rule {
            Some(_) => INPUT_COST,
            None => {
                li += 1;
                dist[li - 1].len()
            }
        };
        if cost >= PART_BUDGET {
            parts.push((start, i + 1));
            start = i + 1;
            cost = 0;
        }
    }
    if start < rows.len() {
        parts.push((start, rows.len()));
    }
    let base = format!("{module}.Board{tagname}");
    let mut files = Vec::new();
    // the board and the clauses
    let mut defs = Vec::new();
    let clauses: Vec<String> = rows.iter().map(|r| big(&pack(&r.lits, wl))).collect();
    let tree = bank(&clauses, &format!("db{tagname}"), "ℕ", &mut defs, 64);
    let mut text = format!(
        "{HEADER}
public import Solution.Theory.{theory}

/-!
# The board {tagname} of {name}

The board of the chart {} of the far graphs on {} vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf {wl} (db{tagname}.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded

/-- The board {tagname}. -/
def board{tagname} : Board :=
  ⟨{},
    {},
    {}⟩
",
        b.index,
        b.far,
        b.n,
        big(&hex_words(&b.cells)),
        big(&hex_words(&b.stars))
    );
    for d in defs {
        write!(text, "\n{}", (&d)).unwrap();
    }
    write!(
        text,
        "
/-- The clauses of the refutation of the board {tagname}. -/
def db{tagname} : Bank ℕ :=
  {}

end {ns}
",
        (&&tree)
    )
    .unwrap();
    files.push((format!("{base}.Clauses"), text));
    // the parts
    let mut li = 0;
    for (p, &(lo, hi)) in parts.iter().enumerate() {
        let mut items = Vec::new();
        for i in lo..hi {
            match &rows[i].rule {
                Some(rule) => items.push(format!(".input {i} {}", rule_term(rule))),
                None => {
                    let e = pack(&dist[li], wh);
                    li += 1;
                    items.push(format!(".learned {i} {}", big(&e)));
                }
            }
        }
        let prev = if p == 0 { format!("{base}.Clauses") } else { format!("{base}.Part{}", p - 1) };
        let text = format!(
            "{HEADER}
public import {prev}

/-!
# The board {tagname} of {name}, part {p}

The rows {lo} to {} of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded

/-- The rows {lo} to {} of the refutation of the board {tagname}. -/
def rows{tagname}_{p} : List Row :=
  [{}]

/-- The rows {lo} to {} are correct. -/
theorem part{tagname}_{p} :
    partOk {theory}.C board{tagname} db{tagname} {wl} {wh} rows{tagname}_{p} {lo} = true := by
  decide +kernel

end {ns}
",
            hi - 1,
            hi - 1,
            items.join(",\n   "),
            hi - 1
        );
        files.push((format!("{base}.Part{p}"), text));
    }
    let last = parts.len() - 1;
    let mut good = format!("good_zero M db{tagname} {wl}");
    for (p, &(_, hi)) in parts.iter().enumerate() {
        good = format!("({good}).extendTo part{tagname}_{p} (n := {hi}) rfl");
    }
    let refuted = format!(
        "/-- The board {tagname} has no model. -/
theorem refuted{tagname} {{X : Type}} {{R : C.Rep X}} (M : board{tagname}.Model C R) : False :=
  false_of_good (last := {})
    ({good})
    (by decide +kernel)
",
        rows.len() - 1
    );
    match b.frame.as_deref() {
        Some("sketch") => {
            files.push((base.clone(), sketch_file(&base, ns, name, theory, b, &tagname, last, &refuted)));
            return files;
        }
        Some("shared") => {
            files.push((base.clone(), shared_file(&base, ns, name, theory, b, &tagname, last, &refuted)));
            return files;
        }
        None | Some("pentagon") => {}
        Some(other) => panic!("unknown frame {other}"),
    }
    // the frame and the conclusion
    let tags: Vec<String> = b.tags.split_whitespace().map(tag_term).collect();
    assert_eq!(tags.len(), b.n);
    let mut hints_of = vec![0usize; b.n * b.n];
    for item in b.hints.split_whitespace() {
        let (c, h) = item.split_once(':').unwrap();
        hints_of[c.parse::<usize>().unwrap()] = h.parse().unwrap();
    }
    let f = b.far;
    let mut defs = Vec::new();
    let nums = |v: &[usize]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    let counts = bank(&nums(&b.counts), &format!("counts{tagname}"), "ℕ", &mut defs, 64);
    let first = bank(&nums(&b.first), &format!("first{tagname}"), "ℕ", &mut defs, 64);
    let second = bank(&nums(&b.second), &format!("second{tagname}"), "ℕ", &mut defs, 64);
    let tagbank = bank(&tags, &format!("tags{tagname}"), "Tag", &mut defs, 64);
    let offsets = bank(&nums(&b.offsets), &format!("offsets{tagname}"), "ℕ", &mut defs, 64);
    let hintbank = bank(&nums(&hints_of), &format!("hints{tagname}"), "ℕ", &mut defs, 64);
    assert_eq!(b.counts.len(), f);
    let mut text = format!(
        "{HEADER}
public import {base}.Part{last}
public import {module}.Census

/-!
# The board {tagname} of {name} has no model

The board of the chart {} of the far graphs on {f} vertices has no model, and the chart is
impossible: it gives a frame (`{theory}.makeFrame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded {theory}
",
        b.index
    );
    for d in defs {
        write!(text, "\n{d}").unwrap();
    }
    write!(
        text,
        "
/-- The far neighbours of the far points of the chart {tagname}. -/
def slots{tagname} : Slots :=
  ⟨{},
    {},
    {}⟩

/-- The first names of the outside neighbours of the far points of the board {tagname}. -/
def offsets{tagname} : Bank ℕ :=
  {}

/-- The names of the board {tagname}. -/
def index{tagname} : Index :=
  ⟨{},
    (· + 1), (· + 6), fun i j => offsets{tagname}.read i + j⟩

/-- The pentagons of the cells of the board {tagname}. -/
def hints{tagname} : Bank ℕ :=
  {}

{refuted}
/-- The chart {tagname} is impossible. -/
theorem absent{tagname} {{X : Type}} [Fintype X] {{R : C.Rep X}} (hfive : Five R) {{x : X}}
    (chart : Chart R x {f} (graphs{f}.read {})) : False := by
  obtain ⟨F⟩ := makeFrame hfive chart slots{tagname} (by decide +kernel)
  exact refuted{tagname} (F.model index{tagname} hints{tagname} (by decide +kernel)
    (by decide +kernel) (by decide +kernel))

end {ns}
",
        &counts,
        &first,
        &second,
        &offsets,
        &tagbank,
        &hintbank,
        b.index
    )
    .unwrap();
    files.push((base.clone(), text));
    files
}

/// The term of a name of a shared frame: `r`, `n<i>`, `f<i>`, `j<s>` or `p<i>.<j>`.
fn name_term(tag: &str) -> String {
    if tag == "r" {
        ".root".to_string()
    } else if let Some(i) = tag.strip_prefix('n') {
        format!(".near {i}")
    } else if let Some(i) = tag.strip_prefix('f') {
        format!(".far {i}")
    } else if let Some(i) = tag.strip_prefix('j') {
        format!(".joint {i}")
    } else if let Some(rest) = tag.strip_prefix('p') {
        let (i, j) = rest.split_once('.').unwrap();
        format!(".privatePt {i} {j}")
    } else {
        panic!("bad name {tag}")
    }
}

/// The conclusion of a board with a sketch frame (`Solution/Theory/Bounded2997/Sketch.lean`).
#[allow(clippy::too_many_arguments)]
fn sketch_file(base: &str, ns: &str, name: &str, theory: &str, b: &BoardData, tagname: &str, last: usize,
               refuted: &str) -> String {
    let f = b.far;
    let graph = b.graph.as_deref().expect("a sketch board has a graph");
    let tags: Vec<String> = b.tags.split_whitespace().map(tag_term).collect();
    assert_eq!(tags.len(), b.n);
    assert_eq!(b.offsets.len(), f);
    let mut defs = Vec::new();
    let nums = |v: &[usize]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    let tagbank = bank(&tags, &format!("tags{tagname}"), "Tag", &mut defs, 64);
    let offsets = bank(&nums(&b.offsets), &format!("offsets{tagname}"), "ℕ", &mut defs, 64);
    let mut text = format!(
        "{HEADER}
public import {base}.Part{last}

/-!
# The board {tagname} of {name} has no model

The board of the chart {} of the far graphs on {f} vertices has no model, and the chart is
impossible: it gives a sketch frame (`{theory}.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded {theory}
",
        b.index
    );
    for d in defs {
        write!(text, "\n{d}").unwrap();
    }
    write!(
        text,
        "
/-- The first names of the outside neighbours of the far points of the board {tagname}. -/
def offsets{tagname} : Bank ℕ :=
  {offsets}

/-- The names of the board {tagname}. -/
def index{tagname} : Index :=
  ⟨{tagbank},
    (· + 1), (· + 6), fun i j => offsets{tagname}.read i + j⟩

{refuted}
/-- The chart {tagname} is impossible. -/
theorem absent{tagname} {{X : Type}} [Fintype X] {{R : C.Rep X}} {{x : X}}
    (chart : Chart R x {f} {graph}) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted{tagname} (F.model index{tagname} (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end {ns}
"
    )
    .unwrap();
    text
}

/// The index of a board with a shared frame: the names `tags` of its names, for the pairs `pairs`.
fn shared_index(tags: &str, n: usize, f: usize, k: usize, pairs: &str, graph: &str, iname: &str,
                board: &str, doc: &str) -> String {
    let terms: Vec<String> = tags.split_whitespace().map(name_term).collect();
    assert_eq!(terms.len(), n);
    format!(
        "
/-- The names of the frame of the names of {doc}. -/
def tags{iname} : Fin {n} → Name {f} {k} :=
  ![{}]

/-- The names of {doc}. -/
def index{iname} : SharedIndex {f} {k} {pairs} {graph} {board} where
  tag := tags{iname}
  valid := by
    change ∀ z : Fin {n}, live {pairs} {graph} (tags{iname} z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags{iname} z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags{iname} z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin {f}, ∃ z, tags{iname} z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin {k}, ∃ z, tags{iname} z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin {f}, ∀ j : Fin (privateCount {pairs} {graph} i),
        ∃ z, tags{iname} z = .privatePt i j) i ⟨j, h⟩
",
        terms.join(", ")
    )
}

/// The conclusion of a board with a shared frame (`Solution/Theory/Bounded2997/SharedBoard.lean`
/// and `SharedProfile.lean`).
#[allow(clippy::too_many_arguments)]
fn shared_file(base: &str, ns: &str, name: &str, theory: &str, b: &BoardData, tagname: &str, last: usize,
               refuted: &str) -> String {
    let f = b.far;
    let (lo, hi) = b.pairs.as_ref().expect("a shared board has pairs");
    let k = lo.len();
    let list = |v: &[usize]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ");
    let graph = b.graph.as_deref().expect("a shared board has a graph");
    let colored = !b.patterns.is_empty();
    let (what, how) = if colored {
        ("the profiles of the shared frames of the chart `SixThree`",
         "each profile `SixThree.K m` of a shared frame gives a model of the board, for the representation in \
          which the atoms `a` and `b` are exchanged or not (`coloredModel`)")
    } else {
        ("the chart", "the chart gives a shared frame (`frames`), which gives a model of the board (`rawModel`)")
    };
    let mut text = format!(
        "{HEADER}
public import {base}.Part{last}

/-!
# The board {tagname} of {name} has no model

The board {tagname} has no model, and {what} are impossible: {how}.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded {theory}
"
    );
    if colored {
        assert_eq!((f, k, graph), (6, 4, "0x70030000000000"));
        write!(text, "\n{refuted}").unwrap();
        for (m, s, tags) in &b.patterns {
            text.push_str(&shared_index(tags, b.n, f, k, "SixThree.P", "SixThree.g", &format!("{tagname}_{m}"),
                &format!("board{tagname}"), &format!("the board {tagname} for the profile {m}")));
            write!(
                text,
                "
/-- The profile {m} of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern{m} {{X : Type}} {{R : C.Rep X}} {{Q : Profile 6 4}}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K {m}).color t) : False :=
  refuted{tagname} (coloredModel index{tagname}_{m} F (SixThree.K {m}).color {s} h (by decide +kernel)
    (by decide +kernel))
"
            )
            .unwrap();
        }
    } else {
        let pairs = format!("pairs{tagname}");
        write!(
            text,
            "
/-- The pairs of far points of the chart {tagname} with a shared outside neighbour. -/
abbrev {pairs} : Pairs {f} {k} :=
  ⟨![{}], ![{}]⟩
",
            list(lo),
            list(hi)
        )
        .unwrap();
        text.push_str(&shared_index(&b.tags, b.n, f, k, &pairs, graph, tagname, &format!("board{tagname}"),
            &format!("the board {tagname}")));
        write!(
            text,
            "
{refuted}
/-- The chart {tagname} is impossible. -/
theorem absent{tagname} {{X : Type}} [Fintype X] {{R : C.Rep X}} {{x : X}}
    (chart : Chart R x {f} {graph}) : False := by
  classical
  obtain ⟨h⟩ := select R x chart
  obtain ⟨s⟩ := selectShared h {pairs} (by decide +kernel)
  obtain ⟨_, ⟨F⟩⟩ := frames h s
  exact refuted{tagname} (rawModel index{tagname} F (by decide +kernel) (by decide +kernel))
"
        )
        .unwrap();
    }
    write!(text, "\nend {ns}\n").unwrap();
    text
}

/// The board modules of the boards `only` (all when empty) of a data file, for the algebra with
/// the module `module`.
pub fn board_modules(module: &str, namespace: &str, name: &str, index: usize, data_name: &str,
                     only: &[String]) -> Vec<(String, String)> {
    let data = load(data_name);
    let own = format!("Solution.{module}");
    let ns = format!("{namespace}.RA{index}");
    let mut files = Vec::new();
    for b in &data.boards {
        let tagname = b.name.clone().unwrap_or_else(|| format!("{}_{}", b.far, b.index));
        if only.is_empty() || only.contains(&tagname) {
            files.extend(board_files(&own, &ns, name, &data.theory, b));
        }
    }
    files.into_iter().map(|(m, t)| (m, wrap_long(&t))).collect()
}

/// The module of the excluded numbers of far points.
fn sizes_file(module: &str, ns: &str, name: &str, data: &Data) -> String {
    let theory = &data.theory;
    let mut imports = format!("public import {module}.Census\n");
    for b in &data.boards {
        writeln!(imports, "public import {module}.Board{}_{}", b.far, b.index).unwrap();
    }
    imports.push_str("import Mathlib.Tactic.IntervalCases\n");
    let mut text = format!(
        "{HEADER}
{imports}
/-!
# The numbers of far points of {name}

Every chart of the far graph of each size is impossible: its vertices do not all have one or two
neighbours (`{theory}.goodChart`), or it is refuted by a board, or by its leaves
(`{theory}.exclude_leaves`).
-/

set_option maxRecDepth 100000

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded {theory}
"
    );
    for &(f, strong) in &data.sizes {
        let graphs: Vec<u128> = data.census[f - 1]
            .iter()
            .map(|g| u128::from_str_radix(g.trim_start_matches("0x"), 16).unwrap())
            .collect();
        let mut cases = Vec::new();
        for (j, &g) in graphs.iter().enumerate() {
            let good = (0..f).all(|u| {
                let d = (0..f).filter(|&v| v != u && edge(g, u, v)).count();
                (1..=2).contains(&d)
            });
            if !good {
                cases.push("    · exact absurd (goodChart R hfive x chart) (by decide +kernel)".to_string());
            } else if data.boards.iter().any(|b| b.far == f && b.index == j) {
                cases.push(format!("    · exact absent{f}_{j} hfive chart"));
            } else if let Some((_, _, p, q)) = data.leaves.iter().find(|l| l.0 == f && l.1 == j) {
                assert!(strong, "leaves are excluded only with seven far points everywhere");
                let list = |v: &[usize]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ");
                cases.push(format!(
                    "    · exact exclude_leaves hfive (uni rfl) chart ![{}] ![{}] (by decide +kernel)\n        \
                     (by decide +kernel)",
                    list(p),
                    list(q)
                ));
            } else {
                panic!("the chart {f}_{j} of {name} is not excluded");
            }
        }
        write!(
            text,
            "
/-- No point has {f} far points. -/
theorem size{f} : SizeExcluded {f} {strong} :=
  excludeSize census{f} fun j hj {{X}} _ R hfive {} x chart => by
    interval_cases j
{}
",
            if strong { "uni" } else { "_" },
            cases.join("\n")
        )
        .unwrap();
    }
    write!(text, "\nend {ns}\n").unwrap();
    text
}

/// The part modules of a certificate of the kind `bounded`, for the algebra with the module
/// `module`.
pub fn files(module: &str, namespace: &str, name: &str, index: usize, data_name: &str) -> Vec<(String, String)> {
    let data = load(data_name);
    let own = format!("Solution.{module}");
    let ns = format!("{namespace}.RA{index}");
    let mut files = if data.census_parts > 0 {
        census_parts_files(&own, &ns, name, &data.census, data.census_parts)
    } else {
        vec![(format!("{own}.Census"), census_file(&own, &ns, name, &data.census))]
    };
    let _ = index;
    if !data.types.is_empty() {
        files.push((format!("{own}.Types"), types_file(&ns, name, &data.theory, &data.types)));
    }
    for b in &data.boards {
        files.extend(board_files(&own, &ns, name, &data.theory, b));
    }
    if data.sizes.is_empty() {
        files.extend(cover_files(&own, &ns, name, &data, data_name));
    } else {
        files.push((format!("{own}.Sizes"), sizes_file(&own, &ns, name, &data)));
    }
    let mut files: Vec<(String, String)> = files.into_iter().map(|(m, t)| (m, wrap_long(&t))).collect();
    files.extend(crate::traces::files(&own, &ns, name, data_name));
    files
}

/// The imports and the theorem of non-representability.
pub fn theorem(module: &str, name: &str, index: usize, data_name: &str) -> (String, String) {
    let data = load(data_name);
    if data.sizes.is_empty() {
        let orders: Vec<usize> =
            crate::traces::load(data_name).expect("trace certificates").orders.iter().map(|o| o.n).collect();
        let excluded: Vec<String> = orders.iter().map(|n| format!("RA{index}.excluded{n}")).collect();
        return (
            format!("Solution.{module}.Charts\npublic import Solution.{module}.Orders"),
            format!(
                "
/-- The algebra {name} is not representable: in a representation, every point has a
hard chart of its far points (`RA{index}.covered`, by a census of graphs and boards with
recorded refutations), so that it has {} points, each of which is excluded by a trace
certificate (`RA{index}.excluded<n>`) (`Solution.Theory.{}`). -/
theorem not_representable_ra{index} : ¬Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.not_representable_of_bounded{index} (by decide +kernel) (by decide +kernel)
    RA{index}.covered {}
",
                {
                    let mut words: Vec<String> = orders.iter().map(|n| n.to_string()).collect();
                    let last = words.pop().unwrap();
                    if words.is_empty() { last } else { format!("{} or {last}", words.join(", ")) }
                },
                data.theory,
                excluded.join(" ")
            ),
        );
    }
    let sizes: Vec<String> = data.sizes.iter().map(|(f, _)| format!("RA{index}.size{f}")).collect();
    (
        format!("Solution.{module}.Sizes\npublic import Solution.{module}.Types"),
        format!(
            "
/-- The algebra {name} is not representable: a representation would be finite, with five
neighbours of the atom `c` at each point (`RA{index}.four`), and the graph of `c` on the points
at the atom `d` from a point would be one of a census, each of which is excluded
(`RA{index}.size4` to `RA{index}.size7`), by boards with recorded refutations among others
(`Solution.Theory.{}`). -/
theorem not_representable_ra{index} : ¬Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.not_representable_of_bounded{index} (by decide +kernel) (by decide +kernel)
    RA{index}.four {}
",
            data.theory,
            sizes.join(" ")
        ),
    )
}

// -------------------------------------------------------------------------------------------
// The census in parts, and the charts of the far points (algebras without `sizes`)

/// The graphs of the census as numbers.
fn census_graphs(census: &[Vec<String>]) -> Vec<Vec<u128>> {
    census
        .iter()
        .map(|level| level.iter().map(|g| u128::from_str_radix(g.trim_start_matches("0x"), 16).unwrap()).collect())
        .collect()
}

/// The pages of one level, as items of a bank: the certificates of each graph of the level below.
fn page_items(certs: &[Vec<u64>]) -> Vec<String> {
    certs
        .iter()
        .map(|c| {
            let items: Vec<String> = c.iter().map(|c| format!("0x{c:x}")).collect();
            format!("[{}]", items.join(", "))
        })
        .collect()
}

/// The module that names the census of a level: `Census` for the levels whose certificates are
/// not split, `Census<k>` for the others.
fn census_module(own: &str, census: &[Vec<String>], parts: usize, size: usize) -> String {
    if size >= 2 && census[size - 2].len() > parts {
        format!("{own}.Census{size}")
    } else {
        format!("{own}.Census")
    }
}

/// The modules of a census whose levels have more than `parts` graphs below them split into
/// parts of `parts` graphs: `Graphs` (the graphs), `Census` (the levels that are not split),
/// `Census<k>/Part<p>` (the certificates of the graphs `p * parts` to `(p + 1) * parts - 1` on
/// `k - 1` vertices) and `Census<k>` (the census on `k` vertices). The certificates are checked by
/// `Bounded.branchCheckSym` of `Solution/Theory/FarCensus.lean`.
fn census_parts_files(own: &str, ns: &str, name: &str, census: &[Vec<String>], parts: usize) -> Vec<(String, String)> {
    let traces = census_traces(census);
    let mut files = Vec::new();
    // the graphs
    let mut text = format!(
        "{HEADER}
public import Solution.Theory.FarCensus

/-!
# The graphs of the census of far graphs for {name}

The graphs on `k` vertices with `GraphLaws` (`Solution.Theory.FarGraphs`), up to isomorphism, for
`k` from 1 to {}: `graphs<k>` lists them.
-/

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded
",
        census.len()
    );
    for (k, level) in census.iter().enumerate() {
        let size = k + 1;
        let mut defs = Vec::new();
        let tree = bank(level, &format!("graphs{size}"), "ℕ", &mut defs, 64);
        for d in defs {
            write!(text, "\n{d}").unwrap();
        }
        write!(text, "\n/-- The graphs on {size} vertices. -/\ndef graphs{size} : Bank ℕ :=\n  {tree}\n").unwrap();
    }
    write!(text, "\nend {ns}\n").unwrap();
    files.push((format!("{own}.Graphs"), text));
    // the levels that are not split
    let mut text = format!(
        "{HEADER}
public import {own}.Graphs

/-!
# The census of far graphs for {name}

The census on `k` vertices (`census<k>`) for the small `k`, by the certificates `pages<k>` of
each graph on `k - 1` vertices and each set of neighbours of a new vertex. The larger levels are
in the modules `Census<k>`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded

/-- The census on one vertex. -/
theorem census1 : Universal graphs1 1 1 :=
  Universal.grow universal_zero (fun _ _ => 2) (fun i hi => by
    obtain rfl : i = 0 := by omega
    decide +kernel)
"
    );
    for size in 2..=census.len() {
        let prev = census[size - 2].len();
        if prev > parts {
            break;
        }
        let mut defs = Vec::new();
        let tree = bank(&page_items(&traces[size - 1]), &format!("pages{size}"), "(List ℕ)", &mut defs, 2);
        for d in defs {
            write!(text, "\n{d}").unwrap();
        }
        write!(
            text,
            "
/-- The certificates of the extensions of the graphs on {p} vertices. -/
def pages{size} : Bank (List ℕ) :=
  {tree}

/-- The certificates of the extensions of the graphs on {p} vertices are correct. -/
theorem pages{size}_ok : ∀ i, i < {prev} → allN (2 ^ {p}) (fun m =>
    branchCheckSym graphs{size} {count} {p} (graphs{p}.read (i + 0)) m ((pages{size}.read i).getD m 0)) =
      true := by
  decide +kernel

/-- The census on {size} vertices. -/
theorem census{size} : Universal graphs{size} {count} {size} :=
  Universal.growPass census{p} fun i hi => pass_of pages{size} 0 {prev} pages{size}_ok i (Nat.zero_le _) hi
",
            p = size - 1,
            count = census[size - 1].len()
        )
        .unwrap();
    }
    write!(text, "\nend {ns}\n").unwrap();
    files.push((format!("{own}.Census"), text));
    // the levels in parts
    for size in 2..=census.len() {
        let prev = census[size - 2].len();
        if prev <= parts {
            continue;
        }
        let p = size - 1;
        let count = census[size - 1].len();
        let items = page_items(&traces[size - 1]);
        let mut cases = Vec::new();
        let mut imports = String::new();
        let nparts = prev.div_ceil(parts);
        for q in 0..nparts {
            let a = q * parts;
            let b = parts.min(prev - a);
            let mut defs = Vec::new();
            let tree = bank(&items[a..a + b], &format!("pages{size}_{q}"), "(List ℕ)", &mut defs, 2);
            let mut text = format!(
                "{HEADER}
public import {own}.Graphs

/-!
# A part of the census of far graphs on {size} vertices for {name}

The certificates of the extensions of the graphs {a} to {} of the census on {p} vertices, for
each set of neighbours of a new vertex.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded
",
                a + b - 1
            );
            for d in defs {
                write!(text, "\n{d}").unwrap();
            }
            write!(
                text,
                "
/-- The certificates of the extensions of the graphs {a} to {last} on {p} vertices. -/
def pages{size}_{q} : Bank (List ℕ) :=
  {tree}

/-- The certificates of the extensions of the graphs {a} to {last} on {p} vertices are correct. -/
theorem pages{size}_{q}_ok : ∀ i, i < {b} → allN (2 ^ {p}) (fun m =>
    branchCheckSym graphs{size} {count} {p} (graphs{p}.read (i + {a})) m ((pages{size}_{q}.read i).getD m 0)) =
      true := by
  decide +kernel

end {ns}
",
                last = a + b - 1
            )
            .unwrap();
            let module = format!("{own}.Census{size}.Part{q}");
            writeln!(imports, "public import {module}").unwrap();
            files.push((module, text));
            let pass = format!("pass_of pages{size}_{q} {a} {b} pages{size}_{q}_ok i (by omega) (by omega)");
            if q + 1 < nparts {
                cases.push(format!("if h : i < {} then {pass} else", a + b));
            } else {
                cases.push(pass);
            }
        }
        let below = census_module(own, census, parts, p);
        let text = format!(
            "{HEADER}
public import {below}
{imports}
/-!
# The census of far graphs on {size} vertices for {name}

The census on {size} vertices, by the certificates of the parts `Census{size}.Part<q>`.
-/

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded

/-- The census on {size} vertices. -/
theorem census{size} : Universal graphs{size} {count} {size} :=
  Universal.growPass census{p} fun i hi =>
    {}

end {ns}
",
            cases.join("\n    ")
        );
        files.push((format!("{own}.Census{size}"), text));
    }
    files
}

/// The graph `g` on `f` vertices satisfies `Bounded2997.Good`.
fn good(f: usize, g: u128) -> bool {
    let near = |u: usize| -> Vec<usize> { (0..f).filter(|&v| edge(g, u, v)).collect() };
    (0..f).all(|u| {
        let nu = near(u);
        let common = |v: usize| near(v).iter().filter(|w| nu.contains(w)).count();
        let miss = (0..f).filter(|&v| v != u && !edge(g, u, v) && common(v) == 0).count();
        !nu.is_empty() && nu.len() + 3 <= f && nu.len() + miss <= 5 && (0..f).all(|v| v == u || common(v) <= 2)
    })
}

/// The modules of the charts of the far points (`Solution/Theory/Bounded2997/Cover.lean`): for each
/// number `f` of far points, `Charts<f>` shows that every chart by a graph of the census on `f`
/// vertices is not `Good`, or hard, or impossible by a board; `Charts` collects them. The boards
/// with `patterns` of the chart `6_3` are combined in `Board6_3`.
fn cover_files(own: &str, ns: &str, name: &str, data: &Data, data_name: &str) -> Vec<(String, String)> {
    let theory = &data.theory;
    let graphs = census_graphs(&data.census);
    let mut files = Vec::new();
    let colored: Vec<&BoardData> = data.boards.iter().filter(|b| !b.patterns.is_empty()).collect();
    if !colored.is_empty() {
        let mut imports = String::new();
        let mut cases = Vec::new();
        let mut ms: Vec<(usize, &str)> = Vec::new();
        for b in &colored {
            assert_eq!((b.far, b.index), (6, 3));
            writeln!(imports, "public import {own}.Board{}", b.name.as_deref().unwrap()).unwrap();
            for (m, _, _) in &b.patterns {
                ms.push((*m, b.name.as_deref().unwrap()));
            }
        }
        ms.sort();
        assert_eq!(ms.iter().map(|x| x.0).collect::<Vec<_>>(), (0..16).collect::<Vec<_>>());
        for (m, _) in &ms {
            cases.push(format!("  · exact pattern{m} F hm"));
        }
        assert_eq!(graphs[5][3], 0x70030000000000);
        let text = format!(
            "{HEADER}
{imports}
/-!
# The chart 6_3 of {name} is impossible

The chart `6_3` gives a shared frame (`{theory}.frames`) with one of the sixteen profiles
`SixThree.K m` (`SixThree.classify`), each of which is impossible by one of the boards
{}.
-/

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded {theory}

/-- The chart 6_3 is impossible. -/
theorem absent6_3 {{X : Type}} [Fintype X] {{R : C.Rep X}} {{x : X}}
    (chart : Chart R x 6 SixThree.g) : False := by
  classical
  obtain ⟨h⟩ := select R x chart
  obtain ⟨s⟩ := selectShared h SixThree.P (by decide +kernel)
  obtain ⟨_, ⟨F⟩⟩ := frames h s
  obtain ⟨m, hm⟩ := SixThree.classify F
  fin_cases m
{}

end {ns}
",
            colored.iter().map(|b| format!("`Board{}`", b.name.as_deref().unwrap())).collect::<Vec<_>>().join(", "),
            cases.join("\n")
        );
        files.push((format!("{own}.Board6_3"), text));
    }
    let parts = data.census_parts.max(1);
    let mut imports = String::new();
    let mut covers = Vec::new();
    for f in 4..=data.census.len() {
        let mut boards: Vec<usize> = data.boards.iter().filter(|b| b.far == f).map(|b| b.index).collect();
        boards.sort();
        boards.dedup();
        let mut head = format!("public import {}\n", census_module(own, &data.census, parts, f));
        for j in &boards {
            writeln!(head, "public import {own}.Board{f}_{j}").unwrap();
        }
        let mut hard = 0;
        let mut bad = 0;
        for (j, &g) in graphs[f - 1].iter().enumerate() {
            if !good(f, g) {
                bad += 1;
            } else if !boards.contains(&j) {
                hard += 1;
            }
        }
        let list = boards.iter().map(|j| j.to_string()).collect::<Vec<_>>().join(", ");
        let count = graphs[f - 1].len();
        let mut cases = Vec::new();
        for j in &boards {
            cases.push(format!("      · exact (absent{f}_{j} chart).elim"));
        }
        let refute = if boards.is_empty() {
            "    · simp at q".to_string()
        } else {
            format!(
                "    · rcases q with {}\n{}",
                vec!["rfl"; boards.len()].join(" | "),
                cases.join("\n")
            )
        };
        let text = format!(
            "{HEADER}
{head}
/-!
# The charts of {name} on {f} far points

Of the {count} graphs of the census on {f} vertices, {bad} are not `Good` (`{theory}.goodChart`),
{hard} are hard charts (`{theory}.charts`), and the charts by the others are impossible by
boards.
-/

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded {theory}

/-- Each graph of the census on {f} vertices is not `Good`, or hard, or refuted by a board. -/
theorem sorted{f} : allN {count} (fun j => !decide (Good {f} (graphs{f}.read j)) ||
    charts.contains ({f}, graphs{f}.read j) || [{list}].contains j) = true := by
  decide +kernel

/-- The points with {f} far points are hard. -/
theorem covered{f} : Covered {f} :=
  covered_of census{f} fun j hj {{X}} _ R x chart => by
    have q := allN_ok sorted{f} hj
    simp only [decide_eq_true (goodChart R x chart), Bool.not_true, Bool.false_or, Bool.or_eq_true,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at q
    rcases q with q | q
    · exact ⟨{f}, _, q, ⟨chart⟩⟩
{refute}

end {ns}
"
        );
        let module = format!("{own}.Charts{f}");
        writeln!(imports, "public import {module}").unwrap();
        files.push((module, text));
        covers.push(format!("  · exact covered{f}"));
    }
    let text = format!(
        "{HEADER}
{imports}import Mathlib.Tactic.IntervalCases

/-!
# Every point of a representation of {name} is hard

For each number of far points from 4 to {}, by the modules `Charts<f>`.
-/

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Bounded {theory}

/-- The points with any number of far points are hard. -/
theorem covered : ∀ f, 4 ≤ f → f ≤ {} → Covered f := by
  intro f lo hi
  interval_cases f
{}

end {ns}
",
        data.census.len(),
        data.census.len(),
        covers.join("\n")
    );
    files.push((format!("{own}.Charts"), text));
    // the orders of the trace certificates, in the form of the theory
    let orders: Vec<usize> = crate::traces::load(data_name).map(|t| t.orders.iter().map(|o| o.n).collect()).unwrap_or_default();
    if !orders.is_empty() {
        let mut imports = String::new();
        let mut text = String::new();
        for n in &orders {
            writeln!(imports, "public import {own}.Trace{n}").unwrap();
            write!(
                text,
                "
/-- No representation with {n} points. -/
theorem excluded{n} : TraceExcluded {n} Profiles{n} := fun w size allowed far x =>
  trace{n} w size allowed (fun y => (far y).imp fun _ h => ⟨hists_sub _ h.1, h.2⟩) x
"
            )
            .unwrap();
        }
        let text = format!(
            "{HEADER}
public import Solution.Theory.{theory}
{imports}
/-!
# The numbers of points of a representation of {name}

The trace certificates `trace<n>` exclude the representations with `n` points in the form of
`{theory}.TraceExcluded`: the degree sequences of the hard charts are among the lists of far
entries `traceHists` of the certificates.
-/

@[expose] public section

namespace {ns}

open Cslib.RelationAlgebra Trace {theory}

/-- The degree sequences of the hard charts are lists of far entries of the certificates. -/
theorem hists_sub : ∀ h ∈ hists, h ∈ traceHists := by
  decide +kernel
{text}
end {ns}
"
        );
        files.push((format!("{own}.Orders"), text));
    }
    files
}
