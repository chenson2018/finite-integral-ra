//! The catalog of small integral relation algebras.
//!
//! `certgen catalog <repo-root> [catalog.json]` writes the library `Catalog`, with one Lean file
//! per algebra under `Catalog/` and the listings of their isomorphism classes, and the proofs
//! about it under `Solution/Catalog/`: whether each algebra is representable, and that the
//! listings are bijections. Each certified representability result also has a challenge under
//! `Challenges/Catalog/` and a matching Comparator configuration under `comparator_configs/Catalog/`.
//!
//! The algebras are read from `catalog.json`. Each entry of `types` names its symmetric diversity
//! atoms (`symm`) and one atom of each pair of nonsymmetric atoms (`nsymm`), and lists its
//! `algebras` in order. An algebra has the list of its diversity `cycles`: the cycle `xyz` means
//! `z <= x ; y`, and `x~` is the converse of `x`. It may also have a certificate of
//! representability (`table`, `strategy`, `refinement` or `valuation`) or of non-representability
//! (`refutation` or `lemmas`), in the formats described in `certify.rs`, from which a theorem is
//! generated.
//!
//! The algebras are numbered as in Roger Maddux's *Relation Algebras* (2006), which is the
//! numbering used in the literature, and the lists are computed rather than transcribed. The
//! `columns` of a type are its potential diversity cycles in the order of Maddux's table of the
//! type, and its atoms are named as there. Each labelled algebra has a number: bit `j` is set
//! when it has the cycle of column `j`. The table lists, for each isomorphism class, the
//! labelling with the least number, in increasing order. `certgen enumerate [catalog.json]`
//! computes this list, fills in a type whose `algebras` are empty, and otherwise checks that the
//! stored cycles agree. `source` describes the table.
//!
//! A certificate of the kind `chunks` is not in the catalog itself but in a file of its own,
//! `catalog.chunks/S<s>N<n>/<index>.json` next to `catalog.json`, and the field `chunks` of the
//! algebra is the name of that file: these certificates are most of the data, tens of megabytes.
//! A catalog that has such a certificate in place is read as well, and written in this form.
//!
//! An algebra can have a field `pebbles`, a number more than 6: `certify` then searches for a
//! refutation by lemmas of this algebra with up to that many pebbles, that is with networks of up
//! to one point less, by the game of `game.rs`. `certgen pebbles` finds the algebras for which
//! this succeeds.
//!
//! An algebra can have a field `search`, a string `"<name> <parameters>"` that names a search
//! which takes too long to be tried on every algebra, such as `"refine 0.1,1.0,0.1,1.0"`: `certify`
//! runs it first for this algebra (see `slow.rs`), `--redo` keeps the certificate of such an
//! algebra and `--redo-all` searches for it again.
//!
//! Two fields of an algebra record whether it is representable. `literature` is what the
//! literature says: `"representable"`, `"non-representable"`, `"open"` when a source says that
//! the question is unresolved, or `"not-found"` when this project has found no statement about
//! it. Its source is Peter Jipsen's list of small integral relation algebras (the `source` of
//! the catalog), unless the algebra has a `reference`, which is a key of the `references` of the
//! catalog; those are written by `certgen literature` (see `literature.rs`). `lean` is what is proved in the Lean catalog:
//! `"representable"`, `"non-representable"`, or `"unproved"`. It always agrees with the
//! certificate: it is `"unproved"` exactly when there is none.
//!
//! Before anything is written, the data is checked independently of Lean: every algebra must be
//! associative, and the algebras of one type must be pairwise non-isomorphic.

use serde::Deserialize;
use std::collections::HashSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// Width of the zero-padded index in file names, so that the files sort in catalog order.
const DIGITS: usize = 4;

const HEADER: &str = "/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module
";

/// A certificate of representability or of non-representability.
#[derive(Clone)]
pub enum Cert {
    Table { group: String, rows: Vec<String> },
    Strategy { rows: Vec<String> },
    Refinement {
        description: String,
        symm: Vec<String>,
        nsymm: Vec<String>,
        cycles: Vec<String>,
        map: Vec<usize>,
        rows: Vec<String>,
    },
    Valuation { period: usize, base: usize, rows: Vec<String> },
    /// A tree of tables: the table of the atoms of two digits.
    Tree { rows: Vec<String> },
    /// A tree of tables on its nodes: the table of the atoms of two digits, with the end of a
    /// node last.
    Node { rows: Vec<String> },
    /// A tree of tables with levels on its nodes: for two digits, the atoms for the two
    /// comparisons of the levels.
    Level { rows: Vec<String> },
    /// A tree of circles: the atoms of the sectors of the circle.
    Circle { atoms: Vec<usize> },
    /// Dense classes of a dense linear order: the matrix of the atoms of a point of one class and
    /// a greater point of another.
    Classes { rows: Vec<String> },
    /// Dense classes of two independent dense orders: for a point of one class and a point of
    /// another that is greater in the first order, the atoms when it is greater and when it is
    /// smaller in the second.
    Orders { rows: Vec<String> },
    /// A model that a Lean file gives for this one algebra, by its name.
    Model { name: String },
    /// A named Lean proof excluding representations of a specific algebra.
    Obstruction { name: String },
    /// A marked ultrametric space: the role of each atom, and whether a triangle with two marked
    /// edges may not have a marked third edge (`triangle`) or one of the role `4` (`wedge`).
    Ultrametric { roles: Vec<usize>, triangle: bool, wedge: bool },
    /// Rules that add one point and keep a class of four-point networks (see `quads.rs`).
    Quads { description: String, quartets: Vec<String>, rules: Vec<String> },
    /// Patches attached one after the other to networks of fine atoms (see `patches.rs`).
    Patches {
        description: String,
        fine: Option<Box<Fine>>,
        witnessed: Vec<String>,
        seeds: Vec<String>,
        tiles: Vec<PatchTile>,
        plans: Vec<Vec<usize>>,
    },
    Refutation { steps: Vec<Vec<usize>> },
    Lemmas { lemmas: Vec<Lemma> },
    /// A refutation by lemmas in chunks, which are checked by separate theorems: `sizes` are the
    /// numbers of lemmas of the chunks. A copy of an earlier lemma is given by the position of
    /// that lemma in the whole list, the position in `automorphisms` of an automorphism of the
    /// atoms, and the points of the extension that form a copy of the image of its network.
    Chunks { automorphisms: Vec<Vec<usize>>, sizes: Vec<usize>, lemmas: Vec<Lemma> },
    /// The algebra number `index` of the type with `symm` symmetric atoms and `nsymm` pairs of
    /// nonsymmetric atoms is not representable, and is a subalgebra: `map` sends each atom to
    /// the atom of the subalgebra that it is below.
    Subalgebra { symm: usize, nsymm: usize, index: usize, map: Vec<usize> },
    /// The algebra is the extension of two representable algebras of the catalog. `first` and
    /// `second` give each of them as its number of symmetric atoms, its number of pairs of
    /// nonsymmetric atoms and its position, and `first_atoms` and `second_atoms` give the atom of
    /// the extension that each of their atoms is.
    Extension { first: [usize; 3], second: [usize; 3], first_atoms: Vec<usize>, second_atoms: Vec<usize> },
    /// Every representation is small, and finitely many boards with recorded refutations cover
    /// it (see `bounded.rs`): `data` names the file of the data.
    Bounded { data: String },
}

/// The fine atoms of a certificate of patches: an atom structure in the format of the catalog,
/// and the atom of the algebra of each of its atoms.
#[derive(Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Fine {
    pub symm: Vec<String>,
    pub nsymm: Vec<String>,
    pub cycles: Vec<String>,
    pub map: Vec<usize>,
}

/// A patch of a certificate of patches: the fine atom of the pair to which it is attached, the
/// rows of the fine atoms among its new points, and for each new point the fine atoms to the old
/// points, at the digit `p * m + q` for the fine atoms `p` and `q` from the ends of the pair.
#[derive(Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct PatchTile {
    pub chord: usize,
    pub inside: Vec<String>,
    pub rows: Vec<String>,
}

/// A lemma of a refutation: a network that occurs in no representation.
#[derive(Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Lemma {
    /// The rows of the table of labels of the network.
    pub net: Vec<String>,
    /// The cycle `(a, b, c)` to witness on the edge `i -> j`, as `[i, j, a, b]`.
    pub cycle: Vec<usize>,
    /// For each consistent extension by a witness, an earlier lemma followed by the points of
    /// the extension that form a copy of its network.
    pub by: Vec<Vec<usize>>,
}

/// What is proved in the Lean catalog about the representability of an algebra.
#[derive(Deserialize, Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    #[serde(rename = "representable")]
    Representable,
    #[serde(rename = "non-representable")]
    NonRepresentable,
    /// The algebra has no certificate.
    #[serde(rename = "unproved")]
    Unproved,
}

impl Status {
    pub fn as_str(self) -> &'static str {
        match self {
            Status::Representable => "representable",
            Status::NonRepresentable => "non-representable",
            Status::Unproved => "unproved",
        }
    }
}

/// What the literature says about the representability of an algebra.
#[derive(Deserialize, Clone, Copy, PartialEq, Eq, Debug)]
pub enum Literature {
    #[serde(rename = "representable")]
    Representable,
    #[serde(rename = "non-representable")]
    NonRepresentable,
    /// A source says that the question is unresolved.
    #[serde(rename = "open")]
    Open,
    /// This project has found no statement about the algebra in the literature.
    #[serde(rename = "not-found")]
    NotFound,
}

impl Literature {
    pub fn as_str(self) -> &'static str {
        match self {
            Literature::Representable => "representable",
            Literature::NonRepresentable => "non-representable",
            Literature::Open => "open",
            Literature::NotFound => "not-found",
        }
    }
}

/// An algebra of the catalog: its diversity cycles as listed, what the literature says about its
/// representability, and its certificate.
#[derive(Deserialize)]
#[serde(from = "RawEntry")]
pub struct Entry {
    pub cycles: Vec<String>,
    pub literature: Literature,
    /// The key, in the `references` of the catalog, of the source of `literature`, when it is not
    /// the list that the type is taken from.
    pub reference: Option<String>,
    /// The number of pebbles up to which `certify` searches for a refutation by lemmas of this
    /// algebra, when it is more than the usual 6: a network of a lemma has one point less.
    /// The refutation is then one in chunks.
    pub pebbles: Option<usize>,
    /// A slow search that `certify` runs first for this algebra, as `"<name> <parameters>"` (see
    /// `slow.rs`).
    pub search: Option<String>,
    pub cert: Option<Cert>,
}

impl Entry {
    /// What the certificate proves in the Lean catalog.
    pub fn lean(&self) -> Status {
        match self.cert {
            Some(
                Cert::Refutation { .. }
                | Cert::Lemmas { .. }
                | Cert::Chunks { .. }
                | Cert::Subalgebra { .. }
                | Cert::Obstruction { .. }
                | Cert::Bounded { .. },
            ) => {
                Status::NonRepresentable
            }
            Some(_) => Status::Representable,
            None => Status::Unproved,
        }
    }

    /// Whether the certificate contradicts the literature.
    pub fn disagrees(&self) -> bool {
        matches!(
            (self.lean(), self.literature),
            (Status::Representable, Literature::NonRepresentable)
                | (Status::NonRepresentable, Literature::Representable)
        )
    }
}

/// The algebras with given symmetric atoms and pairs of nonsymmetric atoms.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TypeEntry {
    pub symm: Vec<String>,
    pub nsymm: Vec<String>,
    /// The table that the order of the algebras of this type is that of.
    #[serde(default)]
    pub source: Option<String>,
    /// The cycles in the order of the columns of the table of this type in Maddux's book. When
    /// present, the algebras of the type are computed by `enumerate`.
    #[serde(default)]
    pub columns: Option<Vec<String>>,
    pub algebras: Vec<Entry>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Catalog {
    pub source: String,
    /// The sources of the `literature` fields that have a `reference`: a key and a citation.
    #[serde(default, with = "references")]
    pub references: Vec<(String, String)>,
    pub types: Vec<TypeEntry>,
}

/// The references are stored as an object, in the order in which they are written.
pub mod references {
    use serde::de::{Deserializer, MapAccess, Visitor};

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<(String, String)>, D::Error> {
        struct Pairs;
        impl<'de> Visitor<'de> for Pairs {
            type Value = Vec<(String, String)>;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("an object of citations")
            }
            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<Self::Value, M::Error> {
                let mut out = Vec::new();
                while let Some(pair) = map.next_entry()? {
                    out.push(pair);
                }
                Ok(out)
            }
        }
        d.deserialize_map(Pairs)
    }
}

/// An algebra as it is stored: at most one of the certificates is present.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawEntry {
    cycles: Vec<String>,
    literature: Literature,
    #[serde(default)]
    reference: Option<String>,
    lean: Status,
    #[serde(default)]
    pebbles: Option<usize>,
    #[serde(default)]
    search: Option<String>,
    table: Option<RawTable>,
    strategy: Option<RawStrategy>,
    refinement: Option<RawRefinement>,
    valuation: Option<RawValuation>,
    tree: Option<RawStrategy>,
    node: Option<RawStrategy>,
    level: Option<RawStrategy>,
    circle: Option<RawCircle>,
    classes: Option<RawStrategy>,
    orders: Option<RawStrategy>,
    model: Option<RawNamed>,
    obstruction: Option<RawNamed>,
    ultrametric: Option<RawUltrametric>,
    patches: Option<RawPatches>,
    quads: Option<RawQuads>,
    subalgebra: Option<RawSubalgebra>,
    extension: Option<RawExtension>,
    refutation: Option<RawRefutation>,
    lemmas: Option<RawLemmas>,
    chunks: Option<RawChunks>,
    bounded: Option<RawBounded>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawBounded {
    data: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawUltrametric {
    roles: Vec<usize>,
    triangle: bool,
    wedge: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawValuation {
    period: usize,
    base: usize,
    rows: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawTable {
    group: String,
    rows: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawStrategy {
    rows: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawRefinement {
    description: String,
    symm: Vec<String>,
    nsymm: Vec<String>,
    cycles: Vec<String>,
    map: Vec<usize>,
    rows: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawRefutation {
    steps: Vec<Vec<usize>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCircle {
    atoms: Vec<usize>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawNamed {
    name: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawQuads {
    description: String,
    quartets: Vec<String>,
    rules: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawPatches {
    description: String,
    #[serde(default)]
    fine: Option<Fine>,
    witnessed: Vec<String>,
    seeds: Vec<String>,
    tiles: Vec<PatchTile>,
    plans: Vec<Vec<usize>>,
}

impl From<RawPatches> for Cert {
    fn from(c: RawPatches) -> Cert {
        Cert::Patches {
            description: c.description,
            fine: c.fine.map(Box::new),
            witnessed: c.witnessed,
            seeds: c.seeds,
            tiles: c.tiles,
            plans: c.plans,
        }
    }
}

/// A certificate of patches from its JSON object.
pub fn patches_cert(value: serde_json::Value) -> Cert {
    let raw: RawPatches = serde_json::from_value(value).unwrap_or_else(|e| panic!("a certificate of patches: {e}"));
    raw.into()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawExtension {
    first: [usize; 3],
    second: [usize; 3],
    first_atoms: Vec<usize>,
    second_atoms: Vec<usize>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawSubalgebra {
    symm: usize,
    nsymm: usize,
    index: usize,
    map: Vec<usize>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawLemmas {
    lemmas: Vec<Lemma>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawChunks {
    automorphisms: Vec<Vec<usize>>,
    sizes: Vec<usize>,
    lemmas: Vec<Lemma>,
}

impl From<RawEntry> for Entry {
    fn from(raw: RawEntry) -> Entry {
        let certs: Vec<Cert> = [
            raw.table.map(|c| Cert::Table { group: c.group, rows: c.rows }),
            raw.strategy.map(|c| Cert::Strategy { rows: c.rows }),
            raw.refinement.map(|c| Cert::Refinement {
                description: c.description,
                symm: c.symm,
                nsymm: c.nsymm,
                cycles: c.cycles,
                map: c.map,
                rows: c.rows,
            }),
            raw.valuation.map(|c| Cert::Valuation { period: c.period, base: c.base, rows: c.rows }),
            raw.tree.map(|c| Cert::Tree { rows: c.rows }),
            raw.node.map(|c| Cert::Node { rows: c.rows }),
            raw.level.map(|c| Cert::Level { rows: c.rows }),
            raw.circle.map(|c| Cert::Circle { atoms: c.atoms }),
            raw.classes.map(|c| Cert::Classes { rows: c.rows }),
            raw.orders.map(|c| Cert::Orders { rows: c.rows }),
            raw.model.map(|c| Cert::Model { name: c.name }),
            raw.obstruction.map(|c| Cert::Obstruction { name: c.name }),
            raw.ultrametric.map(|c| Cert::Ultrametric { roles: c.roles, triangle: c.triangle, wedge: c.wedge }),
            raw.patches.map(Cert::from),
            raw.quads.map(|c| Cert::Quads { description: c.description, quartets: c.quartets, rules: c.rules }),
            raw.refutation.map(|c| Cert::Refutation { steps: c.steps }),
            raw.lemmas.map(|c| Cert::Lemmas { lemmas: c.lemmas }),
            raw.chunks.map(|c| Cert::Chunks { automorphisms: c.automorphisms, sizes: c.sizes, lemmas: c.lemmas }),
            raw.bounded.map(|c| Cert::Bounded { data: c.data }),
            raw.subalgebra.map(|c| Cert::Subalgebra { symm: c.symm, nsymm: c.nsymm, index: c.index, map: c.map }),
            raw.extension.map(|c| Cert::Extension {
                first: c.first,
                second: c.second,
                first_atoms: c.first_atoms,
                second_atoms: c.second_atoms,
            }),
        ]
        .into_iter()
        .flatten()
        .collect();
        assert!(certs.len() <= 1, "an algebra has more than one certificate");
        let entry =
            Entry {
                cycles: raw.cycles,
                literature: raw.literature,
                reference: raw.reference,
                pebbles: raw.pebbles,
                search: raw.search,
                cert: certs.into_iter().next(),
            };
        assert!(
            raw.lean == entry.lean(),
            "\"lean\" is \"{}\" for an algebra whose certificate makes it \"{}\"",
            raw.lean.as_str(),
            entry.lean().as_str()
        );
        entry
    }
}

/// A string as a JSON literal.
fn quote(s: &str) -> String {
    serde_json::to_string(s).unwrap()
}

/// A list of strings as a JSON array on one line.
fn quote_list(items: &[String]) -> String {
    format!("[{}]", items.iter().map(|s| quote(s)).collect::<Vec<_>>().join(", "))
}

/// The numbers as strings.
fn nums(items: &[usize]) -> Vec<String> {
    items.iter().map(|x| x.to_string()).collect()
}

/// A lemma as it is written in the catalog file.
pub fn lemma_json(l: &Lemma) -> String {
    let by: Vec<String> = l.by.iter().map(|r| format!("[{}]", nums(r).join(","))).collect();
    format!("{{\"net\": {}, \"cycle\": [{}], \"by\": [{}]}}", quote_list(&l.net), nums(&l.cycle).join(","), by.join(","))
}

/// The catalog file that is used when none is given: `catalog.json` in the `certgen` directory.
pub fn default_path() -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/catalog.json"))
}

/// The atoms of a cycle such as `ab~b`.
pub fn cycle_atoms(cycle: &str) -> Vec<String> {
    let mut atoms: Vec<String> = Vec::new();
    for c in cycle.chars() {
        if c == '~' {
            let last = atoms.last_mut().unwrap_or_else(|| panic!("bad cycle {cycle}"));
            assert!(!last.ends_with('~'), "bad cycle {cycle}");
            last.push('~');
        } else {
            assert!(c.is_ascii_lowercase(), "bad cycle {cycle}");
            atoms.push(c.to_string());
        }
    }
    assert!(atoms.len() == 3, "bad cycle {cycle}");
    atoms
}

impl Catalog {
    pub fn load(path: &Path) -> Catalog {
        let text = std::fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()));
        let mut value: serde_json::Value = serde_json::from_str(&text)
            .unwrap_or_else(|e| panic!("cannot parse {}: {e}", path.display()));
        // a certificate in chunks is kept in a file of its own, named in its place
        let dir = path.parent().unwrap_or(Path::new("."));
        for t in value["types"].as_array_mut().into_iter().flatten() {
            for alg in t["algebras"].as_array_mut().into_iter().flatten() {
                if let Some(name) = alg.get("chunks").and_then(|c| c.as_str()).map(str::to_string) {
                    let file = dir.join(&name);
                    let text = std::fs::read_to_string(&file)
                        .unwrap_or_else(|e| panic!("cannot read {}: {e}", file.display()));
                    alg["chunks"] = serde_json::from_str(&text)
                        .unwrap_or_else(|e| panic!("cannot parse {}: {e}", file.display()));
                }
            }
        }
        let catalog: Catalog = serde_json::from_value(value)
            .unwrap_or_else(|e| panic!("cannot parse {}: {e}", path.display()));
        for (i, t) in catalog.types.iter().enumerate() {
            let mut names: Vec<&String> = t.symm.iter().chain(&t.nsymm).collect();
            assert!(names.iter().all(|x| x.len() == 1 && x.as_bytes()[0].is_ascii_lowercase()));
            names.sort();
            names.dedup();
            assert!(names.len() == t.symm.len() + t.nsymm.len(), "repeated atom name");
            assert!(
                catalog.types[..i]
                    .iter()
                    .all(|u| (u.symm.len(), u.nsymm.len()) != (t.symm.len(), t.nsymm.len())),
                "repeated type"
            );
        }
        catalog
    }

    /// Write the catalog. The layout is written by hand rather than by `serde_json`, to keep one
    /// group of table rows or of steps per line. A certificate in chunks, which can be many
    /// megabytes, is written to a file of its own, `<name>.chunks/S<s>N<n>/<index>.json` next to
    /// the catalog `<name>.json`, and the catalog has the name of that file in its place. Files
    /// there that no algebra names any more are removed.
    pub fn dump(&self, path: &Path) {
        let dir = path.parent().unwrap_or(Path::new("."));
        let side = format!("{}.chunks", path.file_stem().and_then(|x| x.to_str()).unwrap_or("catalog"));
        let mut kept: Vec<std::path::PathBuf> = Vec::new();
        fn chunks(items: &[String], width: usize) -> Vec<String> {
            let mut lines = vec![String::new()];
            for item in items {
                let line = lines.last_mut().unwrap();
                if !line.is_empty() && line.len() + item.len() + 2 > width {
                    lines.push(item.clone());
                } else if line.is_empty() {
                    line.push_str(item);
                } else {
                    write!(line, ", {item}").unwrap();
                }
            }
            lines
        }
        let nums = |v: &[usize]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
        let mut types = Vec::new();
        for entry in &self.types {
            let mut algebras = Vec::new();
            for (number, alg) in entry.algebras.iter().enumerate() {
                let mut lines = vec![
                    format!("          \"cycles\": {}", quote_list(&alg.cycles)),
                    format!("          \"literature\": {}", quote(alg.literature.as_str())),
                ];
                if let Some(reference) = &alg.reference {
                    assert!(self.references.iter().any(|(key, _)| key == reference), "unknown reference {reference}");
                    lines.push(format!("          \"reference\": {}", quote(reference)));
                }
                lines.push(format!("          \"lean\": {}", quote(alg.lean().as_str())));
                if let Some(pebbles) = alg.pebbles {
                    lines.push(format!("          \"pebbles\": {pebbles}"));
                }
                if let Some(search) = &alg.search {
                    lines.push(format!("          \"search\": {}", quote(search)));
                }
                if let Some(cert) = &alg.cert {
                    let (kind, mut fields, name, items): (&str, Vec<String>, &str, Vec<String>) = match cert {
                        Cert::Table { group, rows } => (
                            "table",
                            vec![format!("\"group\": {}", quote(group))],
                            "rows",
                            rows.iter().map(|r| quote(r)).collect(),
                        ),
                        Cert::Strategy { rows } => {
                            ("strategy", vec![], "rows", rows.iter().map(|r| quote(r)).collect())
                        }
                        Cert::Refinement { description, symm, nsymm, cycles, map, rows } => (
                            "refinement",
                            vec![
                                format!("\"description\": {}", quote(description)),
                                format!("\"symm\": {}", quote_list(symm)),
                                format!("\"nsymm\": {}", quote_list(nsymm)),
                                format!("\"cycles\": {}", quote_list(cycles)),
                                format!("\"map\": [{}]", nums(map).join(", ")),
                            ],
                            "rows",
                            rows.iter().map(|r| quote(r)).collect(),
                        ),
                        Cert::Valuation { period, base, rows } => (
                            "valuation",
                            vec![format!("\"period\": {period}"), format!("\"base\": {base}")],
                            "rows",
                            rows.iter().map(|r| quote(r)).collect(),
                        ),
                        Cert::Tree { rows } => ("tree", vec![], "rows", rows.iter().map(|r| quote(r)).collect()),
                        Cert::Node { rows } => ("node", vec![], "rows", rows.iter().map(|r| quote(r)).collect()),
                        Cert::Level { rows } => ("level", vec![], "rows", rows.iter().map(|r| quote(r)).collect()),
                        Cert::Circle { atoms } => ("circle", vec![], "atoms", nums(atoms)),
                        Cert::Classes { rows } => {
                            ("classes", vec![], "rows", rows.iter().map(|r| quote(r)).collect())
                        }
                        Cert::Orders { rows } => {
                            ("orders", vec![], "rows", rows.iter().map(|r| quote(r)).collect())
                        }
                        Cert::Model { name } => ("model", vec![format!("\"name\": {}", quote(name))], "", vec![]),
                        Cert::Obstruction { name } => {
                            ("obstruction", vec![format!("\"name\": {}", quote(name))], "", vec![])
                        }
                        Cert::Bounded { data } => ("bounded", vec![format!("\"data\": {}", quote(data))], "", vec![]),
                        Cert::Ultrametric { roles, triangle, wedge } => (
                            "ultrametric",
                            vec![
                                format!("\"roles\": [{}]", nums(roles).join(", ")),
                                format!("\"triangle\": {triangle}"),
                                format!("\"wedge\": {wedge}"),
                            ],
                            "",
                            vec![],
                        ),
                        Cert::Quads { description, quartets, rules } => (
                            "quads",
                            vec![
                                format!("\"description\": {}", quote(description)),
                                format!(
                                    "\"quartets\": [\n{}\n            ]",
                                    chunks(&quartets.iter().map(|q| quote(q)).collect::<Vec<_>>(), 84)
                                        .iter()
                                        .map(|line| format!("              {line}"))
                                        .collect::<Vec<_>>()
                                        .join(",\n")
                                ),
                            ],
                            "rules",
                            rules.iter().map(|r| quote(r)).collect(),
                        ),
                        Cert::Patches { description, fine, witnessed, seeds, tiles, plans } => {
                            let mut fields = vec![format!("\"description\": {}", quote(description))];
                            if let Some(f) = fine {
                                fields.push(format!(
                                    "\"fine\": {{\n              \"symm\": {},\n              \"nsymm\": {},\n              \
                                     \"cycles\": [\n{}\n              ],\n              \"map\": [{}]\n            }}",
                                    quote_list(&f.symm),
                                    quote_list(&f.nsymm),
                                    chunks(&f.cycles.iter().map(|c| quote(c)).collect::<Vec<_>>(), 82)
                                        .iter()
                                        .map(|line| format!("                {line}"))
                                        .collect::<Vec<_>>()
                                        .join(",\n"),
                                    nums(&f.map).join(", ")
                                ));
                            }
                            fields.push(format!("\"witnessed\": {}", quote_list(witnessed)));
                            fields.push(format!("\"seeds\": {}", quote_list(seeds)));
                            let tiles: Vec<String> = tiles
                                .iter()
                                .map(|t| {
                                    format!(
                                        "              {{\"chord\": {}, \"inside\": {},\n               \"rows\": [\n{}]}}",
                                        t.chord,
                                        quote_list(&t.inside),
                                        t.rows.iter().map(|r| format!("                {}", quote(r))).collect::<Vec<_>>().join(",\n")
                                    )
                                })
                                .collect();
                            fields.push(format!("\"tiles\": [\n{}\n            ]", tiles.join(",\n")));
                            ("patches", fields, "plans", plans.iter().map(|p| format!("[{}]", nums(p).join(","))).collect())
                        }
                        Cert::Refutation { steps } => (
                            "refutation",
                            vec![],
                            "steps",
                            steps.iter().map(|s| format!("[{}]", nums(s).join(","))).collect(),
                        ),
                        Cert::Extension { first, second, first_atoms, second_atoms } => (
                            "extension",
                            vec![
                                format!("\"first\": [{}]", nums(first).join(", ")),
                                format!("\"second\": [{}]", nums(second).join(", ")),
                                format!("\"first_atoms\": [{}]", nums(first_atoms).join(", ")),
                            ],
                            "second_atoms",
                            nums(second_atoms),
                        ),
                        Cert::Subalgebra { symm, nsymm, index, map } => (
                            "subalgebra",
                            vec![
                                format!("\"symm\": {symm}"),
                                format!("\"nsymm\": {nsymm}"),
                                format!("\"index\": {index}"),
                            ],
                            "map",
                            nums(map),
                        ),
                        Cert::Lemmas { lemmas } => ("lemmas", vec![], "lemmas", lemmas.iter().map(lemma_json).collect()),
                        Cert::Chunks { automorphisms, sizes, lemmas } => (
                            "chunks",
                            vec![
                                format!(
                                    "\"automorphisms\": [{}]",
                                    automorphisms
                                        .iter()
                                        .map(|s| format!("[{}]", nums(s).join(", ")))
                                        .collect::<Vec<_>>()
                                        .join(", ")
                                ),
                                format!("\"sizes\": [{}]", nums(sizes).join(", ")),
                            ],
                            "lemmas",
                            lemmas.iter().map(lemma_json).collect(),
                        ),
                    };
                    let body: Vec<String> =
                        chunks(&items, 84).iter().map(|line| format!("              {line}")).collect();
                    if !name.is_empty() {
                        fields.push(format!("\"{name}\": [\n{}\n            ]", body.join(",\n")));
                    }
                    if kind == "chunks" {
                        let name = format!("{side}/S{}N{}/{}.json", entry.symm.len(), entry.nsymm.len(), number + 1);
                        let file = dir.join(&name);
                        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
                        let text = format!("{{\n            {}\n}}\n", fields.join(",\n            "));
                        // the lines keep their layout, without the indentation of the catalog
                        let text: String = text
                            .lines()
                            .map(|l| {
                                let cut = l.len() - l.trim_start().len();
                                format!("{}\n", &l[cut.min(10)..])
                            })
                            .collect();
                        std::fs::write(&file, text).unwrap();
                        kept.push(file);
                        lines.push(format!("          \"chunks\": {}", quote(&name)));
                    } else {
                        lines.push(format!(
                            "          \"{kind}\": {{\n            {}\n          }}",
                            fields.join(",\n            ")
                        ));
                    }
                }
                algebras.push(format!("        {{\n{}\n        }}", lines.join(",\n")));
            }
            types.push(format!(
                "    {{\n      \"symm\": {},\n      \"nsymm\": {},\n{}      \"algebras\": [\n{}\n      ]\n    }}",
                quote_list(&entry.symm),
                quote_list(&entry.nsymm),
                [
                    entry.source.as_ref().map_or(String::new(), |x| format!("      \"source\": {},\n", quote(x))),
                    entry.columns.as_ref().map_or(String::new(), |x| format!("      \"columns\": {},\n", quote_list(x))),
                ]
                .concat(),
                algebras.join(",\n")
            ));
        }
        let references = if self.references.is_empty() {
            String::new()
        } else {
            let lines: Vec<String> = self
                .references
                .iter()
                .map(|(key, citation)| format!("    {}: {}", quote(key), quote(citation)))
                .collect();
            format!("  \"references\": {{\n{}\n  }},\n", lines.join(",\n"))
        };
        let text = format!(
            "{{\n  \"source\": {},\n{references}  \"types\": [\n{}\n  ]\n}}\n",
            quote(&self.source),
            types.join(",\n")
        );
        std::fs::write(path, text).unwrap_or_else(|e| panic!("cannot write {}: {e}", path.display()));
        // the files of certificates that are gone
        for sub in std::fs::read_dir(dir.join(&side)).into_iter().flatten().flatten() {
            for file in std::fs::read_dir(sub.path()).into_iter().flatten().flatten() {
                let file = file.path();
                if file.extension().is_some_and(|x| x == "json") && !kept.contains(&file) {
                    std::fs::remove_file(&file).unwrap();
                }
            }
        }
    }
}

/// An integral atom structure, with atoms coded by numbers as in the Lean development: `0` is
/// the identity atom, followed by the symmetric atoms, followed by the nonsymmetric atoms, each
/// directly followed by its converse.
#[derive(Clone)]
pub struct Algebra {
    pub names: Vec<String>,
    /// The number of atoms.
    pub k: usize,
    pub conv: Vec<usize>,
    cycles: Vec<bool>,
}

impl Algebra {
    /// Exact converse and cycle table checked by `RA79.sound` in `Solution.Theory.RA79.Separator`.
    pub fn is_ra79(&self) -> bool {
        self.conv == [0, 2, 1, 4, 3] && mask_literal(self) == "0x16ffbd0fbbde47bdac93decf05041041"
    }

    /// The cycle and converse tables used by the proofs of the block obstructions.
    pub fn is_ra1020(&self) -> bool {
        self.conv == [0, 1, 2, 4, 3] && mask_literal(self) == "0x1eee9d0efb5646b45d11d6d7c5041041"
    }

    pub fn is_ra1041(&self) -> bool {
        self.conv == [0, 1, 2, 4, 3] && mask_literal(self) == "0x16eebd0fbb5646b45d11ded745041041"
    }

    /// Match a stored network game by its exact converse and cycle table.
    pub fn network_game(&self) -> Option<(usize, &'static str)> {
        if self.conv != [0, 1, 2, 4, 3] {
            return None;
        }
        let mask = mask_literal(self);
        crate::network::positions::GAMES.iter()
            .find(|g| format!("0x{:x}", g.mask) == mask)
            .map(|g| (g.number, g.proof_name()))
    }

    /// The table used in the network game for 1048.
    pub fn is_ra1048(&self) -> bool {
        self.conv == [0, 1, 2, 4, 3] && mask_literal(self) == "0x16eebd0fbb5646b47f11def7c5041041"
    }

    /// The table used in the network game and line geometry for 1300.
    pub fn is_ra1300(&self) -> bool {
        self.conv == [0, 1, 2, 4, 3] && mask_literal(self) == "0xe3fbd03dbde47bdfe13dee6c5041041"
    }

    pub fn new(symm: &[String], nsymm: &[String], cycles: &[String]) -> Algebra {
        let mut names = vec!["1'".to_string()];
        names.extend(symm.iter().cloned());
        let mut conv: Vec<usize> = (0..=symm.len()).collect();
        for (j, b) in nsymm.iter().enumerate() {
            names.push(b.clone());
            names.push(format!("{b}~"));
            conv.push(2 + symm.len() + 2 * j);
            conv.push(1 + symm.len() + 2 * j);
        }
        let k = names.len();
        let mut alg = Algebra { names, k, conv, cycles: vec![false; k * k * k] };
        let mut todo = Vec::new();
        for x in 0..k {
            todo.extend([(x, 0, x), (0, x, x), (x, alg.conv[x], 0)]);
        }
        for cycle in cycles {
            let code: Vec<usize> = cycle_atoms(cycle)
                .iter()
                .map(|x| alg.names.iter().position(|y| y == x).unwrap_or_else(|| panic!("unknown atom in {cycle}")))
                .collect();
            assert!(code.iter().all(|&x| x != 0));
            todo.push((code[0], code[1], code[2]));
        }
        while let Some((r, u, t)) = todo.pop() {
            if !alg.ok(r, u, t) {
                alg.cycles[(r * k + u) * k + t] = true;
                todo.push((alg.conv[r], t, u));
                todo.push((t, alg.conv[u], r));
            }
        }
        alg
    }

    /// Whether `(a, b, c)` is a cycle, that is `c <= a ; b`.
    #[inline]
    pub fn ok(&self, a: usize, b: usize, c: usize) -> bool {
        self.cycles[(a * self.k + b) * self.k + c]
    }

    /// The diversity atoms.
    pub fn div(&self) -> std::ops::Range<usize> {
        1..self.k
    }

    pub fn triples(&self) -> Vec<(usize, usize, usize)> {
        let k = self.k;
        (0..k * k * k).filter(|&i| self.cycles[i]).map(|i| (i / k / k, i / k % k, i % k)).collect()
    }

    pub fn associative(&self) -> bool {
        let triples = self.triples();
        triples.iter().all(|&(r, q, p)| {
            triples
                .iter()
                .filter(|&&(_, _, q2)| q2 == q)
                .all(|&(u, t, _)| (0..self.k).any(|x| self.ok(x, t, p) && self.ok(r, u, x)))
        })
    }
}

/// All permutations of `0..n`.
pub fn permutations(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![vec![]];
    }
    let mut out = Vec::new();
    for p in permutations(n - 1) {
        for i in 0..n {
            let mut q = p.clone();
            q.insert(i, n - 1);
            out.push(q);
        }
    }
    out.sort();
    out
}

/// The permutations of the atoms that fix the identity and commute with converse.
pub fn automorphisms(s: usize, n: usize) -> Vec<Vec<usize>> {
    let mut perms = Vec::new();
    for ps in permutations(s) {
        for pn in permutations(n) {
            for flips in 0..1usize << n {
                let mut f = vec![0];
                f.extend(ps.iter().map(|x| 1 + x));
                for (j, &c) in pn.iter().enumerate() {
                    let flip = flips >> j & 1;
                    f.push(1 + s + 2 * c + flip);
                    f.push(1 + s + 2 * c + 1 - flip);
                }
                perms.push(f);
            }
        }
    }
    perms
}

/// The algebras of a type in the order of Maddux's table with the given columns: for each
/// isomorphism class the labelling with the least number, where bit `j` of the number of a
/// labelled algebra is set when it has the cycle of column `j`, in increasing order. Each algebra
/// is given by its cycles, in the order of the columns.
fn maddux_order(symm: &[String], nsymm: &[String], columns: &[String]) -> Vec<Vec<String>> {
    let base = Algebra::new(symm, nsymm, &[]);
    let (k, m) = (base.k, columns.len());
    assert!(m < 32, "too many columns");
    // the Peircean orbit of the cycle of each column, and the column of each diversity triple
    let mut column_of = vec![usize::MAX; k * k * k];
    let mut orbits: Vec<Vec<(usize, usize, usize)>> = Vec::new();
    for (j, cycle) in columns.iter().enumerate() {
        let alg = Algebra::new(symm, nsymm, std::slice::from_ref(cycle));
        let orbit: Vec<_> = alg.triples().into_iter().filter(|&(a, b, c)| a * b * c != 0).collect();
        for &(a, b, c) in &orbit {
            assert!(column_of[(a * k + b) * k + c] == usize::MAX, "the column {cycle} repeats a cycle");
            column_of[(a * k + b) * k + c] = j;
        }
        orbits.push(orbit);
    }
    for a in 1..k {
        for b in 1..k {
            for c in 1..k {
                assert!(column_of[(a * k + b) * k + c] != usize::MAX, "a cycle has no column");
            }
        }
    }
    // the action of the automorphisms on the columns
    let actions: Vec<Vec<usize>> = automorphisms(symm.len(), nsymm.len())
        .iter()
        .map(|f| {
            orbits.iter().map(|o| column_of[(f[o[0].0] * k + f[o[0].1]) * k + f[o[0].2]]).collect()
        })
        .collect();
    let mut out = Vec::new();
    for number in 0u32..1 << m {
        let least = actions.iter().all(|act| {
            let image = (0..m).filter(|&j| number >> j & 1 == 1).fold(0u32, |x, j| x | 1 << act[j]);
            number <= image
        });
        if !least {
            continue;
        }
        let mut alg = Algebra::new(symm, nsymm, &[]);
        for j in (0..m).filter(|&j| number >> j & 1 == 1) {
            for &(a, b, c) in &orbits[j] {
                alg.cycles[(a * k + b) * k + c] = true;
            }
        }
        if alg.associative() {
            out.push((0..m).filter(|&j| number >> j & 1 == 1).map(|j| columns[j].clone()).collect());
        }
    }
    out
}

/// Compute the algebras of the types that have `columns`: fill in a type whose algebras are
/// missing, and check the stored cycles of the others.
pub fn enumerate(path: &Path) {
    let mut catalog = Catalog::load(path);
    for entry in &mut catalog.types {
        let Some(columns) = &entry.columns else { continue };
        let (s, n) = (entry.symm.len(), entry.nsymm.len());
        let computed = maddux_order(&entry.symm, &entry.nsymm, columns);
        if entry.algebras.is_empty() {
            entry.algebras = computed
                .into_iter()
                .map(|cycles| Entry { cycles, literature: Literature::NotFound, reference: None, pebbles: None, search: None, cert: None })
                .collect();
            println!("type ({s}, {n}): computed {} algebras", entry.algebras.len());
        } else {
            let stored: Vec<&Vec<String>> = entry.algebras.iter().map(|alg| &alg.cycles).collect();
            assert!(
                stored == computed.iter().collect::<Vec<_>>(),
                "the algebras of type ({s}, {n}) differ from the computed ones"
            );
            println!("type ({s}, {n}): {} algebras, as computed", entry.algebras.len());
        }
    }
    catalog.dump(path);
}

/// Check associativity and pairwise non-isomorphism of the algebras of one type.
fn check(entry: &TypeEntry) {
    let (s, n) = (entry.symm.len(), entry.nsymm.len());
    let perms = automorphisms(s, n);
    let mut seen = HashSet::new();
    for (i, alg) in entry.algebras.iter().enumerate() {
        let index = i + 1;
        let a = Algebra::new(&entry.symm, &entry.nsymm, &alg.cycles);
        assert!(a.associative(), "algebra {index} of type ({s}, {n}) is not associative");
        let canonical = perms
            .iter()
            .map(|f| {
                let mut image: Vec<_> = a.triples().iter().map(|&(r, u, t)| (f[r], f[u], f[t])).collect();
                image.sort();
                image
            })
            .min()
            .unwrap();
        assert!(
            seen.insert(canonical),
            "algebra {index} of type ({s}, {n}) is isomorphic to an earlier one"
        );
    }
}

fn module_name(s: usize, n: usize, index: usize) -> String {
    format!("Catalog.Atoms{}.S{s}N{n}.RA{index:0DIGITS$}", 1 + s + 2 * n)
}

fn lean_names(names: &[String]) -> String {
    if names.len() == 1 {
        names[0].clone()
    } else {
        format!("[{}]", names.join(", "))
    }
}

/// Join `items` with commas into lines of at most 100 characters.
fn wrap(items: &[String], indent: &str) -> String {
    wrap_within(items, indent, 100)
}

/// The items separated by commas, in lines of at most `width` characters with the indentation.
fn wrap_within(items: &[String], indent: &str, width: usize) -> String {
    let mut lines = vec![String::new()];
    for item in items {
        let line = lines.last_mut().unwrap();
        if !line.is_empty() && indent.len() + line.chars().count() + item.chars().count() + 3 > width {
            lines.push(item.clone());
        } else if line.is_empty() {
            line.push_str(item);
        } else {
            write!(line, ", {item}").unwrap();
        }
    }
    lines.join(&format!(",\n{indent}"))
}

/// A Lean list of lists of digits, one row per line, with long rows wrapped.
fn rows_text(rows: &[String]) -> String {
    rows.iter()
        .map(|row| {
            let digits: Vec<String> = row.chars().map(|c| c.to_digit(36).unwrap().to_string()).collect();
            format!("[{}]", wrap(&digits, "      "))
        })
        .collect::<Vec<_>>()
        .join(",\n     ")
}

/// A number given in hexadecimal (as `0x...`) as the Lean list of its base `2 ^ 64` digits, least
/// significant first, as `FastRef.words` reads it.
fn words(hex: &str) -> Vec<String> {
    let digits: Vec<char> = hex.trim_start_matches("0x").chars().collect();
    let mut out = Vec::new();
    let mut end = digits.len();
    while end > 0 {
        let start = end.saturating_sub(16);
        let chunk: String = digits[start..end].iter().collect();
        let trimmed = chunk.trim_start_matches('0');
        out.push(format!("0x{}", if trimmed.is_empty() { "0" } else { trimmed }));
        end = start;
    }
    while out.len() > 1 && out.last().is_some_and(|w| w == "0x0") {
        out.pop();
    }
    out
}

/// The kernel's work, in bits, of one theorem of the check of a table (`FastTable.checkRows`): a
/// row costs about `k * k * size * size` bits.
const TABLE_BUDGET: usize = 400_000_000;

/// The matrices of a table for `FastTable.mat`: for each diversity atom `c`, the list of the rows
/// `x`, each the number whose bit `y` is set when the entry in row `x` and column `y` is `c`,
/// written as the list of its words of 64 bits (`FastRef.words`).
fn fast_table_text(k: usize, rows: &[String]) -> String {
    let size = rows.len();
    let table: Vec<Vec<usize>> =
        rows.iter().map(|r| r.chars().map(|x| x.to_digit(36).unwrap() as usize).collect()).collect();
    assert!(table.iter().all(|r| r.len() == size), "a table that is not square");
    (1..k)
        .map(|c| {
            // the rows as items for `wrap`, a row of several words split into one item per word
            let mut items: Vec<String> = Vec::new();
            for row in &table {
                let hex: String = (0..size.div_ceil(4))
                    .rev()
                    .map(|d| {
                        let value: u32 =
                            (0..4).filter(|&j| 4 * d + j < size && row[4 * d + j] == c).map(|j| 1 << j).sum();
                        char::from_digit(value, 16).unwrap()
                    })
                    .collect();
                let w = words(&hex);
                match w.split_last() {
                    Some((last, [])) => items.push(format!("[{last}]")),
                    Some((last, rest)) => {
                        items.push(format!("[{}", rest[0]));
                        items.extend(rest[1..].iter().cloned());
                        items.push(format!("{last}]"));
                    }
                    None => unreachable!(),
                }
            }
            format!("[{}]", wrap_within(&items, "    ", 96))
        })
        .collect::<Vec<_>>()
        .join(",\n   ")
}

/// The rows of a local strategy for `FastRef.checkPart`: for each atom `c`, the list of the
/// rows `(a, b)` in the order `a * k + b`, each `0` unless `(a, b)` is a defect of `c` (diversity
/// atoms with `(a, b, c)` a cycle), and otherwise the row `(c * k + a) * k + b` of the
/// certificate as a number whose base 16 digit `p * k + q` is the entry in column `p * k + q`,
/// written as the list of its words of 64 bits (`FastRef.words`).
fn fast_rows_text(alg: &Algebra, rows: &[String]) -> String {
    let k = alg.k;
    assert!(k <= 16, "a local strategy with more than 16 atoms");
    assert_eq!(rows.len(), k * k * k, "a local strategy with the wrong number of rows");
    (0..k)
        .map(|c| {
            // the rows as items for `wrap`, a row of several words split into one item per word
            let mut items: Vec<String> = Vec::new();
            for i in 0..k * k {
                let (a, b) = (i / k, i % k);
                if a == 0 || b == 0 || !alg.ok(a, b, c) {
                    items.push("[]".to_string());
                    continue;
                }
                let row: Vec<u32> = rows[c * k * k + i].chars().map(|x| x.to_digit(36).unwrap()).collect();
                assert_eq!(row.len(), k * k, "a row of a local strategy with the wrong length");
                assert!(row.iter().all(|&x| (x as usize) < k), "a label that is not an atom");
                let hex: String = row.iter().rev().map(|&x| char::from_digit(x, 16).unwrap()).collect();
                let w = words(&hex);
                match w.split_last() {
                    Some((last, [])) => items.push(format!("[{last}]")),
                    Some((last, rest)) => {
                        items.push(format!("[{}", rest[0]));
                        items.extend(rest[1..].iter().cloned());
                        items.push(format!("{last}]"));
                    }
                    None => unreachable!(),
                }
            }
            format!("[{}]", wrap_within(&items, "    ", 96))
        })
        .collect::<Vec<_>>()
        .join(",\n   ")
}

/// The `integral_cycles%` term of an atom structure.
fn structure_term(symm: &[String], nsymm: &[String], cycles: &[String]) -> String {
    let mut term = String::from("integral_cycles%");
    if !symm.is_empty() {
        write!(term, " (symm := {})", lean_names(symm)).unwrap();
    }
    if !nsymm.is_empty() {
        write!(term, " (nsymm := {})", lean_names(nsymm)).unwrap();
    }
    let triples: Vec<String> = cycles.iter().map(|c| format!("({})", cycle_atoms(c).join(", "))).collect();
    if triples.is_empty() {
        return term;
    }
    if format!("  {term} {}", triples.join(" ")).len() <= 100 {
        return format!("{term} {}", triples.join(" "));
    }
    let mut lines = vec![String::new()];
    for triple in &triples {
        let line = lines.last_mut().unwrap();
        if !line.is_empty() && format!("    {line} {triple}").len() > 100 {
            lines.push(triple.clone());
        } else if line.is_empty() {
            line.push_str(triple);
        } else {
            write!(line, " {triple}").unwrap();
        }
    }
    for line in lines {
        write!(term, "\n    {line}").unwrap();
    }
    term
}

/// Wrap a docstring to lines of at most 100 characters.
fn paragraph(text: &str) -> String {
    let mut lines = vec![String::new()];
    for word in text.split_whitespace() {
        let line = lines.last_mut().unwrap();
        if !line.is_empty() && line.chars().count() + word.chars().count() + 1 > 100 {
            lines.push(word.to_string());
        } else if line.is_empty() {
            line.push_str(word);
        } else {
            write!(line, " {word}").unwrap();
        }
    }
    lines.join("\n")
}

/// The import and the theorem for the certificate of an algebra, if it has one.
/// The table of labels of a network in base 8, as `CycleCode.codeNet` reads it.
fn net_code(net: &[String]) -> String {
    assert!(net.len() <= 8, "a network of a lemma has more than 8 points");
    let mut code = String::new();
    for row in net.iter().rev() {
        for _ in row.len()..8 {
            code.push('0');
        }
        code.extend(row.chars().rev());
    }
    let code = code.trim_start_matches('0');
    format!("0o{}", if code.is_empty() { "0" } else { code })
}

/// The modules of the chunks of a refutation in chunks of the algebra with the module `module`
/// in the namespace `namespace`: a module with the code of the algebra and the automorphisms,
/// and a module for each chunk, which imports the modules of the chunks that it uses.
fn chunk_files(
    module: &str,
    namespace: &str,
    name: &str,
    index: usize,
    automorphisms: &[Vec<usize>],
    sizes: &[usize],
    lemmas: &[Lemma],
) -> Vec<(String, String)> {
    let list = |items: &[usize]| format!("[{}]", nums(items).join(", "));
    let mut files = Vec::new();
    let auts: Vec<String> = automorphisms
        .iter()
        .map(|s| {
            let mut inverse = vec![0; s.len()];
            for (a, &b) in s.iter().enumerate() {
                inverse[b] = a;
            }
            format!("({}, {})", list(s), list(&inverse))
        })
        .collect();
    files.push((
        format!("Solution.{module}.Base"),
        format!(
            "{HEADER}
public import {module}
public import Solution.Theory.Chunks

/-!
# The refutation of {name}: the code of the algebra and its automorphisms
-/

@[expose] public section

namespace {namespace}.RA{index}

open Cslib.RelationAlgebra

/-- The code of the cycles of `ra{index}`. -/
abbrev code : CycleCode := IntegralAtom.codeOf (inferInstance : LawfulAtomStructure ra{index})

/-- The automorphisms of the atoms that the refutation uses, each with its inverse. -/
def auts : List (List ℕ × List ℕ) :=
  [{}]

end {namespace}.RA{index}
",
            wrap(&auts, "   ")
        ),
    ));
    // the chunk and the position in it of every lemma
    let mut place = Vec::with_capacity(lemmas.len());
    for (c, &size) in sizes.iter().enumerate() {
        place.extend((0..size).map(|t| (c, t)));
    }
    assert_eq!(place.len(), lemmas.len(), "the sizes of the chunks do not add up");
    let mut start = 0;
    for (c, &size) in sizes.iter().enumerate() {
        let chunk = &lemmas[start..start + size];
        // the earlier lemmas that the chunk uses, in the order of their first use
        let mut imports: Vec<usize> = Vec::new();
        for l in chunk {
            for r in &l.by {
                assert!(place[r[0]].0 < c, "a lemma uses a lemma that is not in an earlier chunk");
                if !imports.contains(&r[0]) {
                    imports.push(r[0]);
                }
            }
        }
        let mut prev: Vec<usize> = imports.iter().map(|&t| place[t].0).collect();
        prev.sort();
        prev.dedup();
        let refs: Vec<String> = imports
            .iter()
            .map(|&t| format!("({}, {})", prev.iter().position(|&p| p == place[t].0).unwrap(), place[t].1))
            .collect();
        let nets: Vec<String> =
            imports.iter().map(|&t| format!("({}, {})", lemmas[t].net.len(), net_code(&lemmas[t].net))).collect();
        // a chunk with a lemma on 8 points, whose extensions have 9 points, is wide: it is
        // checked by `CycleCode.checkChunkW` of `Solution.Theory.Chunks9`
        // (`CERTGEN_WIDE_ALL` makes every chunk wide, to test the checker)
        let wide = chunk.iter().any(|l| l.net.len() >= 8) || std::env::var_os("CERTGEN_WIDE_ALL").is_some();
        let items: Vec<String> = chunk
            .iter()
            .map(|l| {
                let mut items = vec![format!("⟨{}", l.net.len()), net_code(&l.net)];
                items.extend(l.cycle.iter().map(|x| x.to_string()));
                // the distinct copies, and for each extension the position of its copy
                let mut distinct: Vec<&Vec<usize>> = Vec::new();
                let mut positions: Vec<String> = Vec::new();
                for r in &l.by {
                    let at = distinct.iter().position(|d| *d == r).unwrap_or_else(|| {
                        distinct.push(r);
                        distinct.len() - 1
                    });
                    positions.push(at.to_string());
                }
                // a copy in base 8 (base 16 in a wide chunk): the position of the lemma, the
                // automorphism, the point that goes to the witness, and the points of the copy,
                // the last one first, filled up to eight digits
                let copies: Vec<String> = distinct
                    .iter()
                    .map(|r| {
                        let witness: Vec<usize> = (0..r.len() - 2).filter(|&x| r[2 + x] == l.net.len()).collect();
                        assert_eq!(witness.len(), 1, "a copy that does not contain the witness once");
                        let pos = imports.iter().position(|&t| t == r[0]).unwrap();
                        if wide {
                            assert!(r[1] < 16 && r.len() <= 10 && r[2..].iter().all(|&x| x < 16));
                            let points: String = (0..8).rev().map(|x| r.get(2 + x).map_or('0', |&p| char::from_digit(p as u32, 16).unwrap())).collect();
                            format!("0x{pos:x}{:x}{:x}{points}", r[1], witness[0])
                        } else {
                            assert!(r[1] < 8 && r.len() <= 10 && r[2..].iter().all(|&x| x < 8));
                            let points: String = (0..8).rev().map(|x| r.get(2 + x).map_or('0', |&p| (b'0' + p as u8) as char)).collect();
                            format!("0o{pos:o}{}{}{points}", r[1], witness[0])
                        }
                    })
                    .collect();
                for list in [copies, positions] {
                    match list.split_last() {
                        None => items.push("[]".to_string()),
                        Some((last, [])) => items.push(format!("[{last}]")),
                        Some((last, rest)) => {
                            items.push(format!("[{}", rest[0]));
                            items.extend(rest[1..].iter().cloned());
                            items.push(format!("{last}]"));
                        }
                    }
                }
                let last = items.pop().unwrap();
                items.push(format!("{last}⟩"));
                wrap_within(&items, "    ", 98)
            })
            .collect();
        let mut imported: String = prev.iter().map(|p| format!("public import Solution.{module}.Part{p}\n")).collect();
        if wide {
            imported.push_str("public import Solution.Theory.Chunks9\n");
        }
        let check = if wide { "dead_of_checkChunkW" } else { "dead_of_checkChunk" };
        let earlier: String = prev.iter().map(|p| format!("lemmas{p}.map (fun l => (l.n, l.code))")).collect::<Vec<_>>().join(",\n       ");
        let dead: String = prev.iter().map(|p| format!("CycleCode.dead_cons dead{p} <|\n      ")).collect();
        files.push((
            format!("Solution.{module}.Part{c}"),
            format!(
                "{HEADER}
public import Solution.{module}.Base
{imported}
/-!
# The refutation of {name}, part {c}
-/

set_option maxRecDepth 100000

@[expose] public section

namespace {namespace}.RA{index}

open Cslib.RelationAlgebra

/-- The lemmas of part {c}. -/
def lemmas{c} : List CycleCode.ChunkLemma :=
  [{}]

/-- The networks of the lemmas of part {c} are well formed and occur in no representation. -/
theorem dead{c} : ∀ p ∈ lemmas{c}.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.{check} _
    (auts := auts)
    (prev :=
      [{earlier}])
    (refs :=
      [{}])
    (imports :=
      [{}])
    ({dead}CycleCode.dead_nil)
    (by decide +kernel)

end {namespace}.RA{index}
",
                items.join(",\n   "),
                wrap_within(&refs, "       ", 98),
                wrap_within(&nets, "       ", 98)
            ),
        ));
        start += size;
    }
    files
}

fn certificate(cert: &Option<Cert>, name: &str, index: usize, own: &str, own_alg: &Algebra) -> (String, String) {
    let game_module;
    let (module, theorem): (&str, String) = match cert {
        Some(Cert::Obstruction { name: proof }) => {
            let game_namespace;
            let (module, namespace) = match proof.as_str() {
                "crossing-graph" => {
                    assert_eq!(own, module_name(0, 2, 79));
                    assert!(own_alg.is_ra79());
                    ("Solution.Theory.RA79.Nonrepresentable", "RA79")
                }
                "transpose-blocks" => {
                    assert_eq!(own, module_name(2, 1, 1020));
                    assert!(own_alg.is_ra1020());
                    ("Solution.Theory.Blocks.Nonrepresentable1020", "Blocks.RA1020")
                }
                "exterior-blocks" => {
                    assert_eq!(own, module_name(2, 1, 1041));
                    assert!(own_alg.is_ra1041());
                    ("Solution.Theory.Blocks.Nonrepresentable", "Blocks.RA1041")
                }
                "eight-point-game" | "nine-point-game" => {
                    assert_eq!(own_alg.network_game(), Some((index, proof.as_str())));
                    assert_eq!(own, module_name(2, 1, index));
                    game_module = format!("Solution.Theory.RA{index}.Nonrepresentable");
                    game_namespace = format!("RA{index}");
                    (game_module.as_str(), game_namespace.as_str())
                }
                "profile-game" => {
                    assert_eq!(own, module_name(2, 1, 1048));
                    assert!(own_alg.is_ra1048());
                    ("Solution.Theory.RA1048.Nonrepresentable", "RA1048")
                }
                "line-geometry" => {
                    assert_eq!(own, module_name(2, 1, 1300));
                    assert!(own_alg.is_ra1300());
                    ("Solution.Theory.RA1300.Nonrepresentable", "RA1300")
                }
                _ => panic!("unknown obstruction {proof}"),
            };
            (
                module,
                format!(
                    "
/-- The algebra {name} has no representation on any base. -/
theorem not_representable_ra{index} : ¬Representable (ComplexAlgebra ra{index}) :=
  {namespace}.not_representable
"
                ),
            )
        }
        Some(Cert::Bounded { data }) => return crate::bounded::theorem(own, name, index, data),
        Some(Cert::Chunks { sizes, lemmas, .. }) => {
            assert!(lemmas.last().is_some_and(|l| l.net.len() == 1), "the last lemma is not the single point");
            assert_eq!(sizes.last(), Some(&1), "the single point is not a chunk of its own");
            let last = sizes.len() - 1;
            return (
                format!("Solution.{own}.Part{last}"),
                rewrap_doc(&format!(
                    "
/-- The algebra {name} is not representable: the {} lemmas of the parts `RA{index}.Part0` to
`RA{index}.Part{last}` are a refutation, and the last of them is the network on a single
point. -/
theorem not_representable_ra{index} : ¬Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.not_representable_of_dead (RA{index}.dead{last} (1, 0) (by decide))
",
                    lemmas.len()
                )),
            );
        }
        Some(Cert::Extension { first, second, first_atoms, second_atoms }) => {
            let list = |items: &[usize]| items.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ");
            return (
                format!(
                    "Solution.Theory.Extension\npublic import Solution.{}\npublic import Solution.{}",
                    module_name(first[0], first[1], first[2]),
                    module_name(second[0], second[1], second[2])
                ),
                format!(
                    "
{}
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_extension
    S{}N{}.representable_ra{} S{}N{}.representable_ra{}
    [{}] [{}]
    (by decide +kernel)
",
                    paragraph(&format!(
                        "/-- The algebra {name} is representable: it is the extension, in the sense of \
                         Comer, of the algebra number {} of type ⟨1, {}, {}⟩ by the algebra number {} of \
                         type ⟨1, {}, {}⟩, which are representable. The lists give the atom of {name} \
                         of each of their atoms. -/",
                        first[2], first[0], first[1], second[2], second[0], second[1]
                    )),
                    first[0],
                    first[1],
                    first[2],
                    second[0],
                    second[1],
                    second[2],
                    list(first_atoms),
                    list(second_atoms)
                ),
            );
        }
        Some(Cert::Subalgebra { symm, nsymm, index: sub, map }) => {
            let items: Vec<String> = map.iter().map(|x| x.to_string()).collect();
            return (
                format!(
                    "Solution.Theory.Refinement\npublic import Solution.{}",
                    module_name(*symm, *nsymm, *sub)
                ),
                format!(
                    "
{}
theorem not_representable_ra{index} : ¬Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.not_representable_of_subalgebra S{symm}N{nsymm}.not_representable_ra{sub}
    [{}]
    (by decide +kernel)
",
                    paragraph(&format!(
                        "/-- The algebra {name} is not representable: the list maps each atom to the \
                         atom above it of a subalgebra, which is the algebra number {sub} of type \
                         ⟨1, {symm}, {nsymm}⟩ and is not representable. -/"
                    )),
                    items.join(", ")
                ),
            );
        }
        Some(Cert::Table { group, rows }) => {
            let points = if rows.len() == 1 { "1 point".to_string() } else { format!("{} points", rows.len()) };
            let origin = match group.strip_prefix("AS(").and_then(|x| x.strip_suffix(')')).and_then(|x| x.split_once(", ")) {
                Some((order, no)) => format!(
                    "which is the association scheme number {no} of order {order} in the classification of \
                     Hanaki and Miyamoto"
                ),
                None => match group.strip_prefix("construction: ") {
                    Some(rest) => format!("which comes from {rest}"),
                    None => format!("which comes from a colouring of the group `{group}`"),
                },
            };
            let (k, size) = (own_alg.k, rows.len());
            let symm = (0..k).filter(|&a| own_alg.conv[a] == a).count() - 1;
            let nsymm = (k - 1 - symm) / 2;
            let mask = mask_literal(own_alg);
            // The rows are checked in parts of about `TABLE_BUDGET / (k * k * size * size)` rows,
            // each a separate theorem, so that the kernel's memory stays below about 1 GB.
            let per = (TABLE_BUDGET / (k * k * size * size)).max(1);
            let count = size.div_ceil(per);
            let depth = if size > 100 { "set_option maxRecDepth 10000 in\n" } else { "" };
            let mut text = format!(
                "
{depth}/-- The table of {name}, a representation on {points}: entry `c - 1` lists the rows of the atom `c`,
where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from `x` to `y`. -/
noncomputable def ra{index}Table : List (List (List ℕ)) :=
  [{}]
",
                fast_table_text(k, rows)
            );
            let cover = if count == 1 {
                "(FastTable.covered_of_checkRows (by decide +kernel))".to_string()
            } else {
                text.push_str("\nset_option Elab.async false\n");
                let mut parts = Vec::new();
                for i in 0..count {
                    let (lo, hi) = (i * size / count, (i + 1) * size / count);
                    write!(
                        text,
                        "
/-- The rows {lo} to {} of the table of {name}. -/
theorem ra{index}_rows{i} :
    FastTable.Covered (FastTable.tableCode {symm} {nsymm} {mask}) {size}
      ra{index}Table {lo} {hi} :=
  FastTable.covered_of_checkRows (by decide +kernel)
",
                        hi - 1
                    )
                    .unwrap();
                    parts.push(format!("ra{index}_rows{i}"));
                }
                let last = parts.pop().unwrap();
                let joins: String =
                    parts.iter().map(|p| format!("FastTable.covered_join {p} <|\n      ")).collect();
                format!("({joins}{last})")
            };
            write!(
                text,
                "
/-- The algebra {name} is representable: the table `ra{index}Table` is a representation on
{points}, {origin}. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_fastTable {mask} {size}
    ra{index}Table (by decide +kernel) (by decide +kernel)
    {cover}
"
            )
            .unwrap();
            ("Solution.Theory.FastTable", rewrap_doc(&text))
        }
        Some(Cert::Tree { rows }) => (
            "Solution.Theory.TreeTable",
            format!(
                "
/-- The algebra {name} is representable: the table gives a representation on the sequences of
digits with finite support, where the atom of two sequences is the entry of the table at their
digits at the first index where they differ. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_treeTable
    [{}]
    (by decide +kernel)
",
                rows_text(rows)
            ),
        ),
        Some(Cert::Node { rows }) => (
            "Solution.Theory.NodeTable",
            format!(
                "
/-- The algebra {name} is representable: the table gives a representation on the nodes of a tree
with levels in the rational numbers, where the atom of two nodes is the entry of the table at
their digits at the first index where they differ, and the last row and column stand for the end
of a node. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_nodeTable
    [{}]
    (by decide +kernel)
",
                rows_text(rows)
            ),
        ),
        Some(Cert::Level { rows }) => (
            "Solution.Theory.LevelTable",
            format!(
                "
/-- The algebra {name} is representable: the table gives a representation on nodes of a tree with
levels in the rational numbers, no two with the same level, where the atom of two nodes is the
entry of the table at their digits at the first index where they differ and at the comparison of
their levels. The last row and column stand for the end of a node. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_levelTable
    [{}]
    (by decide +kernel)
",
                rows_text(rows)
            ),
        ),
        Some(Cert::Circle { atoms }) => (
            "Solution.Theory.CircleTable",
            format!(
                "
/-- The algebra {name} is representable: the list gives a tree of circles, a representation on the
sequences with finite support of points of a dense subset of a circle, where the atom of two
sequences is given by the integer part of the clockwise distance of their points at the first
index where they differ, on a circle whose circumference is the length of the list. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_circleTable [{}] (by decide +kernel)
",
                atoms.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")
            ),
        ),
        Some(Cert::Classes { rows }) => (
            "Solution.Theory.ClassOrder",
            format!(
                "
/-- The algebra {name} is representable: the matrix gives a representation on a dense linear order
divided into dense classes, where the atom of a point and a greater point is the entry of the
matrix at their classes. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_classOrder
    [{}]
    (by decide +kernel)
",
                rows_text(rows)
            ),
        ),
        Some(Cert::Orders { rows }) => (
            "Solution.Theory.TwoOrders",
            format!(
                "
/-- The algebra {name} is representable: the matrix gives a representation on two independent
dense linear orders divided into dense classes, where the atom of a point and a point that is
greater in the first order is given by their classes and their comparison in the second order. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_twoOrders
    [{}]
    (by decide +kernel)
",
                rows_text(rows)
            ),
        ),
        Some(Cert::Ultrametric { roles, triangle, wedge }) => (
            "Solution.Theory.MarkedUltrametric",
            format!(
                "
/-- The algebra {name} is representable: the list gives the roles of its atoms in a marked
ultrametric space, a representation on the natural numbers in which the hue of a pair is given
by the distance of its points and one hue is split into a marked and an unmarked atom, so that
no triangle has three hues; a triangle with two marked edges has no third marked edge if the
first flag holds, and no third edge of the role `4` if the second does. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_markedUltrametric [{}] {triangle} {wedge} (by decide +kernel)
",
                nums(roles).join(", ")
            ),
        ),
        Some(cert @ Cert::Patches { .. }) => ("Solution.Theory.Patches", patches_text(own_alg, cert, name, index)),
        Some(cert @ Cert::Quads { .. }) => ("Solution.Theory.Quads", quads_text(own_alg, cert, name, index)),
        Some(Cert::Model { name: model }) => match model.as_str() {
            "weighted-tree" => (
                "Solution.Theory.WeightedTree",
                format!(
                    "
/-- The algebra {name} is representable: it is the algebra of the weighted tree of
`Solution.Theory.WeightedTree`, a representation on the nodes of a tree with infinitely many
children per node, where of two unrelated nodes the one that is deeper below the place where they
part is the first of a pair labelled by a nonsymmetric atom, and the depth below a child is
weighted by a power of two that grows with the child. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_weightedTree (by decide +kernel)
"
                ),
            ),
            "product-depth-tree" => (
                "Solution.Theory.ProductDepthTree",
                format!(
                    "
/-- The algebra {name} is representable: it is the algebra of the tree with products of depths
of `Solution.Theory.ProductDepthTree`, a representation on the nodes of a tree with infinitely
many children per node, where the nonsymmetric atom is the order of the tree and two unrelated
nodes are labelled by the first or the second symmetric atom according as the product of their
depths below the place where they part is larger or smaller than a fixed cut. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_productDepthTree (by decide +kernel)
"
                ),
            ),
            "three-block-extension" => ("Solution.Theory.RA1042.Representation", crate::ra1042::proof()),
            "colored-binary-tree" => (
                "Solution.Theory.RA365",
                format!(
                    "
/-- The algebra {name} is representable. The binary trees of `Solution.Theory.RA365`
grow by one leaf for each new witness. At each split the colors of the leaves determine
the two bits that label each pair across the split. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_tree365 (by decide +kernel)
"
                ),
            ),
            "triangle-free-split" => (
                "Solution.Theory.TriangleFreeSplit",
                format!(
                    "
/-- The algebra {name} is representable: it is a triangle-free split, in the sense of
`Solution.Theory.TriangleFreeSplit`, of the algebra $17_{{37}}$, whose symmetric atom is split
into `a` and `b` so that `bbb` is the only triangle of diversity atoms that is no longer a cycle.
The representation is built one point at a time from fresh witnesses in the
valuation representation of $17_{{37}}$ with the period 2 and the base 3, given by its rows. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_triangleFreeSplit 2 1 2 3 [[0, 1, 1], [0, 2, 3]]
    (by decide +kernel) (by decide +kernel)
"
                ),
            ),
            _ => panic!("unknown model {model}"),
        },
        Some(Cert::Strategy { rows }) => (
            "Solution.Theory.FastRefinement",
            format!(
                "
/-- The local strategy of {name}: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair of
diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose base 16 digit `p * k + q`
is the label of the edge from a new point witnessing `(a, b)` to a point reached by `p` and left by
`q`. -/
def ra{index}Strategy : List (List (List ℕ)) :=
  [{}]

/-- The algebra {name} is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_fastStrategy [{}]
    (FastRef.words [{}])
    ra{index}Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))
",
                fast_rows_text(own_alg, rows),
                nums(&own_alg.conv).join(", "),
                wrap(&words(&mask_literal(own_alg)), "      ")
            ),
        ),
        Some(Cert::Refinement { description, symm, nsymm, cycles, map, rows }) => {
            let refined = Algebra::new(symm, nsymm, cycles);
            let k = refined.k;
            let conv = nums(&refined.conv).join(", ");
            let doc = paragraph(&format!(
                "/-- The cycles of a refinement of the atom structure of {name}, the atom structure \
                 of {description}: the atom structure \
                 `{}`, with atoms coded as in `IntegralAtom.code`. Bit `(a * {k} + b) * {k} + c` is \
                 set when `(a, b, c)` is a cycle. -/",
                structure_term(symm, nsymm, cycles).split_whitespace().collect::<Vec<_>>().join(" ")
            ));
            let parts: String = (0..k)
                .map(|c| {
                    format!(
                        "
/-- Part {c} of the check of the strategy of the refinement: the edges labelled {c}. -/
theorem ra{index}_part{c} :
    FastRef.checkPart {k} ra{index}RefConv ra{index}RefMask
      (RACert.nth [] ra{index}RefStrategy {c}) {c} = true := by
  decide +kernel
"
                    )
                })
                .collect();
            let chain: String = (0..k).rev().map(|c| format!("FastRef.allLt_succ ra{index}_part{c} <|
      ")).collect();
            (
                "Solution.Theory.FastRefinement",
                format!(
                    "
{doc}
noncomputable def ra{index}RefMask : ℕ :=
  FastRef.words
    [{}]

/-- The converses of the atoms of the refinement. -/
def ra{index}RefConv : List ℕ := [{conv}]

/-- The local strategy of the refinement: entry `a * {k} + b` of list `c` is `[]` unless `(a, b)` is
a pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose base 16 digit
`p * {k} + q` is the label of the edge from a new point witnessing `(a, b)` to a point reached by
`p` and left by `q`. -/
def ra{index}RefStrategy : List (List (List ℕ)) :=
  [{}]
{parts}
/-- The algebra {name} is representable: the list maps the atoms of the refinement onto its atoms,
and the table is a local strategy for the refinement, which gives a representation on a countable
set. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_fastRefinement {k} ra{index}RefConv ra{index}RefMask
    [{}]
    ra{index}RefStrategy (by decide +kernel) (by decide +kernel)
    ({chain}FastRef.allLt_zero)
",
                    wrap(&words(&mask_literal(&refined)), "     "),
                    fast_rows_text(&refined, rows),
                    map.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")
                ),
            )
        }
        Some(Cert::Valuation { period, base, rows }) => {
            let doc = paragraph(&format!(
                "/-- The algebra {name} is representable on the sequences of digits modulo {base}, \
                 indexed by the integers, that vanish below some index: the atom of a pair of \
                 sequences that first differ at the index `n` is in row `n % {period}` of the \
                 table, in the column of the digit of the difference at `n`. -/"
            ));
            (
                "Solution.Theory.Valuation",
                format!(
                    "
{doc}
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_valuation {period} {base}
    [{}]
    (by decide +kernel)
",
                    rows_text(rows)
                ),
            )
        }
        Some(Cert::Refutation { steps }) => {
            let steps: Vec<String> = steps
                .iter()
                .map(|step| {
                    let args = step.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ");
                    if step.len() == 1 { format!(".drop {args}") } else { format!(".witness {args}") }
                })
                .collect();
            (
                "Solution.Theory.Refutation",
                format!(
                    "
/-- The algebra {name} is not representable: the list is a refutation. -/
theorem not_representable_ra{index} : ¬Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.not_representable_of_refutation
    [{}]
    (by decide +kernel)
",
                    wrap(&steps, "     ")
                ),
            )
        }
        Some(Cert::Lemmas { lemmas }) => {
            let list = |items: Vec<String>| format!("[{}]", items.join(", "));
            let lemmas: Vec<String> = lemmas
                .iter()
                .enumerate()
                .map(|(t, l)| {
                    // the network as its number of points and its labels in base 8, and each
                    // earlier lemma as how far back it is
                    let mut code = String::new();
                    for row in l.net.iter().rev() {
                        for _ in row.len()..8 {
                            code.push('0');
                        }
                        code.extend(row.chars().rev());
                    }
                    assert!(l.net.len() <= 8, "a network of a lemma has more than 8 points");
                    let code = code.trim_start_matches('0');
                    let code = if code.is_empty() { "0" } else { code };
                    let mut items = vec![format!("⟨{}", l.net.len()), format!("0o{code}")];
                    items.extend(l.cycle.iter().map(|x| x.to_string()));
                    let refs: Vec<String> = l
                        .by
                        .iter()
                        .map(|r| {
                            format!(
                                "({}, {})",
                                t - 1 - r[0],
                                list(r[1..].iter().map(|x| x.to_string()).collect())
                            )
                        })
                        .collect();
                    match refs.split_last() {
                        None => items.push("[]⟩".to_string()),
                        Some((last, [])) => items.push(format!("[{last}]⟩")),
                        Some((last, rest)) => {
                            items.push(format!("[{}", rest[0]));
                            items.extend(rest[1..].iter().cloned());
                            items.push(format!("{last}]⟩"));
                        }
                    }
                    wrap(&items, "      ")
                })
                .collect();
            (
                "Solution.Theory.Refutation",
                format!(
                    "
/-- The algebra {name} is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra{index} : ¬Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.not_representable_of_lemmas
    [{}]
    (by decide +kernel)
",
                    lemmas.join(",\n     ")
                ),
            )
        }
        None => ("Cslib.Foundations.RelationAlgebra.IntegralCycles", String::new()),
    };
    (module.to_string(), rewrap_doc(&theorem))
}

/// Wrap again the documentation comments of generated declarations.
fn rewrap_doc(theorem: &str) -> String {
    let mut out = String::new();
    let mut rest = theorem;
    while let Some(start) = rest.find("/-- ") {
        // the comment may already be wrapped, with its end on a line of its own
        let Some(len) = rest[start..].find("-/\n") else { break };
        let doc = &rest[start + 4..start + len];
        let words: Vec<&str> = doc.split_whitespace().collect();
        out.push_str(&rest[..start]);
        out.push_str(&paragraph(&format!("/-- {} -/", words.join(" "))));
        out.push('\n');
        rest = &rest[start + len + 3..];
    }
    out.push_str(rest);
    out
}

/// The module of the trusted catalog that defines one algebra.
fn algebra_file(entry: &TypeEntry, index: usize) -> String {
    let (s, n, total) = (entry.symm.len(), entry.nsymm.len(), entry.algebras.len());
    let alg = &entry.algebras[index - 1];
    let given = if alg.cycles.is_empty() {
        "with no diversity cycles".to_string()
    } else {
        format!("with diversity cycles `{}`", alg.cycles.join(" "))
    };
    let name = format!("${index}_{{{total}}}$");
    let plural = |x: usize| if x == 1 { "" } else { "s" };
    let table = entry.source.as_ref().expect("a type has no `source`");
    let intro = paragraph(&format!(
        "Algebra {name} in the numbering of Maddux: number {index} among the algebras with \
         {s} symmetric diversity atom{} and {n} pair{} of nonsymmetric atoms, in the order \
         of {table}, where it is given {given}.",
        plural(s),
        plural(n)
    ));
    format!(
        "{HEADER}
public import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-!
# Integral relation algebra {index} of {total} of type ⟨1, {s}, {n}⟩

{intro}
-/

@[expose] public section

namespace RACatalog.S{s}N{n}

open Cslib.RelationAlgebra

/-- The atom structure of the integral relation algebra {name}. -/
abbrev ra{index} : AtomStructure (IntegralAtom (Fin {s}) (Fin {n})) :=
  {}

instance : LawfulAtomStructure ra{index} := by integral_cycles_lawful

end RACatalog.S{s}N{n}
",
        structure_term(&entry.symm, &entry.nsymm, &alg.cycles)
    )
}

/// The indices of the triples of the columns of a type, as in `CycleCode.numOf`.
fn column_indices(entry: &TypeEntry) -> Option<String> {
    let columns = entry.columns.as_ref()?;
    let base = Algebra::new(&entry.symm, &entry.nsymm, &[]);
    let indices: Vec<String> = columns
        .iter()
        .map(|cycle| {
            let code: Vec<usize> = cycle_atoms(cycle)
                .iter()
                .map(|x| base.names.iter().position(|y| y == x).unwrap())
                .collect();
            ((code[0] * base.k + code[1]) * base.k + code[2]).to_string()
        })
        .collect();
    Some(format!("[{}]", indices.join(", ")))
}

/// The module of the solution about one algebra: the mask of its cycles, which is used to compare
/// isomorphism classes, and whether it is representable, if it has a certificate.
fn algebra_proof_file(entry: &TypeEntry, index: usize) -> String {
    let (s, n, total) = (entry.symm.len(), entry.nsymm.len(), entry.algebras.len());
    let alg = &entry.algebras[index - 1];
    let name = format!("${index}_{{{total}}}$");
    let own_alg = Algebra::new(&entry.symm, &entry.nsymm, &alg.cycles);
    let (module, theorem) = certificate(&alg.cert, &name, index, &module_name(s, n, index), &own_alg);
    let import = if alg.cert.is_some() { format!("public import {module}\n") } else { String::new() };
    let title = match alg.lean() {
        Status::NonRepresentable => " is not representable",
        Status::Representable => " is representable",
        Status::Unproved => "",
    };
    let mask = mask_literal(&own_alg);
    let class = format!("⟦⟨_, (inferInstance : LawfulAtomStructure ra{index})⟩⟧");
    let lemma = match column_indices(entry) {
        None => format!(
            "/-- The mask of the cycles of `ra{index}`. -/
theorem mask_ra{index} :
    IsoClass.HasMask (s := {s}) (n := {n})
      {class} {mask} :=
  ⟨_, _, rfl, by decide +kernel⟩"
        ),
        Some(cols) => format!(
            "/-- The mask of the cycles of `ra{index}`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra{index} :
    IsoClass.HasLeastMask (s := {s}) (n := {n})
      {cols}
      {class} {mask} :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩"
        ),
    };
    format!(
        "{HEADER}
public import {}
public import Solution.Theory.Distinct
{import}
/-!
# The integral relation algebra {name}{title}
-/

@[expose] public section

namespace RACatalog.S{s}N{n}

open Cslib.RelationAlgebra IntegralAtom

{lemma}
{theorem}
end RACatalog.S{s}N{n}
",
        module_name(s, n, index)
    )
}

/// The module of the solution about one algebra as `catalog` would write it with the certificate
/// `cert`, followed by `#print axioms` of its theorem: a scratch file for checking a certificate
/// before it is stored.
pub fn proof_file_with(path: &Path, s: usize, n: usize, index: usize, cert: Cert) -> String {
    let mut catalog = Catalog::load(path);
    let entry = catalog.types.iter_mut().find(|t| t.symm.len() == s && t.nsymm.len() == n).expect("no such type");
    entry.algebras[index - 1].cert = Some(cert);
    let kind = if entry.algebras[index - 1].lean() == Status::Representable { "representable" } else { "not_representable" };
    format!("{}
#print axioms RACatalog.S{s}N{n}.{kind}_ra{index}
", algebra_proof_file(entry, index))
}

const NUMBERS: [&str; 10] =
    ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine"];

/// The mask of the cycles of an atom structure, as in `IntegralAtom.cycleCode`: bit
/// `(a * k + b) * k + c` is set when `(a, b, c)` is a cycle.
pub fn mask_literal(alg: &Algebra) -> String {
    let k = alg.k;
    let bit = |i: usize| alg.ok(i / k / k, i / k % k, i % k);
    let digits = (k * k * k).div_ceil(4);
    let hex: String = (0..digits)
        .rev()
        .map(|d| {
            let value: u32 =
                (0..4).filter(|&j| 4 * d + j < k * k * k && bit(4 * d + j)).map(|j| 1 << j).sum();
            char::from_digit(value, 16).unwrap()
        })
        .collect();
    let trimmed = hex.trim_start_matches('0');
    format!("0x{}", if trimmed.is_empty() { "0" } else { trimmed })
}

/// A bit vector as a hexadecimal literal, bit `i` the bit of `2 ^ i`.
fn bits_hex(bits: &[bool]) -> String {
    let digits = bits.len().div_ceil(4);
    let hex: String = (0..digits)
        .rev()
        .map(|d| {
            let value: u32 = (0..4).filter(|&j| 4 * d + j < bits.len() && bits[4 * d + j]).map(|j| 1 << j).sum();
            char::from_digit(value, 16).unwrap()
        })
        .collect();
    let trimmed = hex.trim_start_matches('0');
    format!("0x{}", if trimmed.is_empty() { "0" } else { trimmed })
}

/// The number of plans that one theorem checks.
const PLAN_BATCH: usize = 16;

/// The number of rules of a certificate of quads that one theorem checks.
const RULE_BATCH: usize = 8;

/// The theorem of representability by a certificate of quads (`Solution.Theory.Quads`): the data,
/// one theorem for the check of each batch of rules, and the theorem that assembles them.
fn quads_text(alg: &Algebra, cert: &Cert, name: &str, index: usize) -> String {
    let Cert::Quads { description, quartets, .. } = cert else { unreachable!() };
    assert!(crate::quads::check(alg, cert), "the certificate of quads of {name} fails its check");
    let d = crate::quads::data(alg, cert).unwrap();
    let k = alg.k;
    let list = |v: &[usize]| format!("[{}]", v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "));
    let rules: Vec<String> = d
        .rules
        .iter()
        .map(|(key, row)| list(&key.iter().chain(row.iter()).copied().collect::<Vec<_>>()))
        .collect();
    let age = words(&bits_hex(&d.age));
    let doc = paragraph(&format!(
        "/-- The certificate of quads of {name}: {description}. Its {} admitted quartets up to a \
         relabelling of the four points are kept by its {} rules, one for each cycle of diversity \
         atoms. -/",
        quartets.len(),
        d.rules.len()
    ));
    let batches: Vec<(usize, usize)> =
        (0..d.rules.len()).step_by(RULE_BATCH).map(|lo| (lo, RULE_BATCH.min(d.rules.len() - lo))).collect();
    let parts: String = batches
        .iter()
        .enumerate()
        .map(|(j, (lo, n))| {
            format!(
                "
/-- The check of the rules {lo} to {} of `ra{index}Quads`. -/
theorem ra{index}_rules{j} : ra{index}Quads.checkRules {k} {lo} {n} = true := by
  decide +kernel
",
                lo + n - 1
            )
        })
        .collect();
    let chain: String = (0..batches.len())
        .rev()
        .map(|j| format!("Quads.Data.checkRule_batch ra{index}_rules{j} <|\n      "))
        .collect();
    format!(
        "
{doc}
noncomputable def ra{index}Quads : Quads.Data where
  conv := {}
  age := FastRef.words
    [{}]
  rules := [
    {}]

set_option Elab.async false
{parts}
/-- The algebra {name} is representable: the certificate of quads `ra{index}Quads` passes its
checks, which gives a representation on a countable set. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_quads ra{index}Quads (by decide +kernel)
    {} (by decide +kernel)
    ({chain}Quads.Data.checkRule_zero)
    (by decide +kernel)
",
        list(&alg.conv),
        wrap(&age, "     "),
        rules.join(",\n    "),
        d.rules.len(),
    )
}

/// The theorem of representability by a certificate of patches (`Solution.Theory.Patches`): the
/// data, one theorem for the check of each patch, and the theorem that assembles them.
fn patches_text(alg: &Algebra, cert: &Cert, name: &str, index: usize) -> String {
    let Cert::Patches { description, fine, .. } = cert else { unreachable!() };
    assert!(crate::patches::check(alg, cert), "the certificate of patches of {name} fails its check");
    let d = crate::patches::data(alg, cert).unwrap();
    let k = alg.k;
    let list = |v: &[usize]| format!("[{}]", v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "));
    let mask = |bits: &[bool]| {
        let w = words(&bits_hex(bits));
        if w.len() == 1 { w[0].clone() } else { format!("FastRef.words\n    [{}]", wrap(&w, "     ")) }
    };
    let tiles: Vec<String> = d
        .tiles
        .iter()
        .map(|(c, inside, rows)| {
            let inside: Vec<String> = inside.iter().map(|r| list(r)).collect();
            let rows: Vec<String> = rows.iter().map(|r| format!("[{}]", wrap(&nums(r), "        "))).collect();
            // the first line also holds the chord, so the lists inside are wrapped earlier
            let inside = wrap_within(&inside, "         ", 86);
            format!("⟨{c}, [{}],\n      [{}]⟩", inside, rows.join(",\n       "))
        })
        .collect();
    let plans: Vec<String> = d
        .plans
        .iter()
        .map(|(key, ops)| {
            let mut parts = vec![list(key)];
            parts.extend(ops.iter().map(|o| list(o)));
            format!("[{}]", parts.join(", "))
        })
        .collect();
    let what = match fine {
        Some(f) => format!(
            "The fine atoms `{}` (numbered from `0`), with the diversity cycles {}, stand for the \
             atoms `{}` of the algebra.",
            Algebra::new(&f.symm, &f.nsymm, &f.cycles).names.join(" "),
            f.cycles.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>().join(" "),
            list(&f.map)
        ),
        None => "The fine atoms are the atoms of the algebra.".to_string(),
    };
    let doc = paragraph(&format!(
        "/-- The certificate of patches of {name}: {description}. {what} The patches, attached to \
         networks of fine atoms that keep the demands of `witnessed` witnessed, witness every cycle \
         by the plans. -/"
    ));
    let parts: String = (0..d.tiles.len())
        .map(|t| {
            format!(
                "
/-- The check of the patch {t} of `ra{index}Patches`. -/
theorem ra{index}_tile{t} : ra{index}Patches.checkTile {k} {t} = true := by
  decide +kernel
"
            )
        })
        .collect();
    let chain: String =
        (0..d.tiles.len()).rev().map(|t| format!("FastRef.allLt_succ ra{index}_tile{t} <|\n      ")).collect();
    // the plans in batches, each checked by a theorem of its own
    let batches: Vec<(usize, usize)> =
        (0..d.plans.len()).step_by(PLAN_BATCH).map(|lo| (lo, PLAN_BATCH.min(d.plans.len() - lo))).collect();
    let plan_parts: String = batches
        .iter()
        .enumerate()
        .map(|(j, (lo, n))| {
            format!(
                "
/-- The check of the plans {lo} to {} of `ra{index}Patches`. -/
theorem ra{index}_plans{j} : ra{index}Patches.checkPlans {k} {lo} {n} = true := by
  decide +kernel
",
                lo + n - 1
            )
        })
        .collect();
    let plan_chain: String = (0..batches.len())
        .rev()
        .map(|j| format!("Patches.Data.checkPlan_batch ra{index}_plans{j} <|\n      "))
        .collect();
    format!(
        "
{doc}
noncomputable def ra{index}Patches : Patches.Data where
  m := {}
  conv := {}
  cycles := {}
  proj := {}
  witnessed := {}
  tiles := [
    {}]
  seeds := {}
  plans := [
    {}]

set_option Elab.async false
{parts}{plan_parts}
/-- The algebra {name} is representable: the certificate of patches `ra{index}Patches` passes its
checks, which gives a representation on the natural numbers. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_patches ra{index}Patches (by decide +kernel)
    ({chain}FastRef.allLt_zero)
    {} (by decide +kernel)
    ({plan_chain}Patches.Data.checkPlan_zero)
    (by decide +kernel)
",
        d.m,
        list(&d.conv),
        mask(&d.ok),
        list(&d.proj),
        mask(&d.hard),
        tiles.join(",\n    "),
        mask(&d.allow),
        wrap(&plans, "    "),
        d.plans.len(),
    )
}

/// The module that re-exports the algebras of one type and lists their isomorphism classes.
fn type_file(entry: &TypeEntry) -> String {
    let (s, n, total) = (entry.symm.len(), entry.nsymm.len(), entry.algebras.len());
    let imports: String = (1..=total).map(|i| format!("public import {}\n", module_name(s, n, i))).collect();
    let classes: Vec<String> = (1..=total)
        .map(|i| format!("⟦⟨_, (inferInstance : LawfulAtomStructure ra{i})⟩⟧"))
        .collect();
    format!(
        "{HEADER}
{imports}
/-!
# The integral relation algebras of type ⟨1, {s}, {n}⟩

This module collects the {total} algebra{} of the catalog with {s} symmetric diversity atom{} and
{n} pair{} of nonsymmetric atoms, and lists their isomorphism classes.
-/

@[expose] public section

namespace RACatalog.S{s}N{n}

open Cslib.RelationAlgebra IntegralAtom

{}/-- The isomorphism classes of the algebras of the catalog of type ⟨1, {s}, {n}⟩, in the order of
the catalog: `cls i` is the class of the algebra number `i + 1`. -/
def cls : Fin {total} → IsoClass.ofSymmNsymm {s} {n} :=
  #v[{}].get

end RACatalog.S{s}N{n}
",
        if total == 1 { "" } else { "s" },
        if s == 1 { "" } else { "s" },
        if n == 1 { "" } else { "s" },
        // a long listing needs a larger recursion depth to elaborate
        if total > 200 { "set_option maxRecDepth 100000 in\n" } else { "" },
        classes.join(",\n    ")
    )
}

/// The proof that the listing of one type is a bijection.
fn type_proof_file(entry: &TypeEntry) -> String {
    let (s, n, total) = (entry.symm.len(), entry.nsymm.len(), entry.algebras.len());
    let k = 1 + s + 2 * n;
    let masks: Vec<String> = entry
        .algebras
        .iter()
        .map(|alg| mask_literal(&Algebra::new(&entry.symm, &entry.nsymm, &alg.cycles)))
        .collect();
    let imports: String =
        (1..=total).map(|i| format!("public import Solution.{}\n", module_name(s, n, i))).collect();
    let steps: String = (1..=total).map(|i| format!("      refine .cons mask_ra{i} ?_\n")).collect();
    let (reason, apply) = match column_indices(entry) {
        None => (
            "The listing has no repetition because the masks of the cycles of its algebras, listed in the
proof, have distinct canonical forms, and it is complete because it has as many entries as there
are isomorphism classes."
                .to_string(),
            "IsoClass.bijective_of_checkDistinct _".to_string(),
        ),
        Some(cols) => (
            "The listing has no repetition because each of its algebras is the least labelling of its
isomorphism class, for the number formed by the cycles of the columns of its table, and these
numbers increase along the listing. It is complete because it has as many entries as there are
isomorphism classes."
                .to_string(),
            format!("IsoClass.bijective_of_least _\n    {cols}"),
        ),
    };
    format!(
        "{HEADER}
public import Catalog.Atoms{k}.S{s}N{n}
public import Solution.Counts.Atoms{k}.Symm{s}Nsymm{n}
{imports}
/-!
# The catalog lists every algebra of type ⟨1, {s}, {n}⟩ exactly once

{reason}
-/

public section

namespace RACatalog.S{s}N{n}

open Cslib Cslib.RelationAlgebra IntegralAtom

{}theorem cls_bijective : Function.Bijective cls :=
  {apply}
    [{}]
    (by
{steps}      exact .nil)
    (by decide +kernel) IsoClass.card_ofSymmNsymm_{}_{} (by decide)

/-- Every finite integral relation algebra of type ⟨1, {s}, {n}⟩ is isomorphic to the algebras of
exactly one class of the catalog. -/
theorem existsUnique_cls {{A : Type*}} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = {s})
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * {n}) :
    ∃! i, ∃ (g : Set (Cycle (Fin {s}) (Fin {n}))) (h : LawfulAtomStructure (ofCycles g)),
      cls i = ⟦⟨g, h⟩⟧ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) :=
  IsoClass.existsUnique_of_bijective cls cls_bijective hA hs hn

end RACatalog.S{s}N{n}
",
        if total > 200 { "set_option maxRecDepth 100000 in\n" } else { "" },
        wrap(&masks, "     "),
        NUMBERS[s],
        NUMBERS[n]
    )
}

/// The index type of the listing of the classes with `k` atoms, and the injection of the index
/// type of each type into it.
fn atoms_index(types: &[&TypeEntry]) -> (String, Vec<String>) {
    let fins: Vec<String> = types.iter().map(|t| format!("Fin {}", t.algebras.len())).collect();
    let injections = (0..types.len())
        .map(|i| {
            let mut inj = if i + 1 < types.len() { "Sum.inl x".to_string() } else { "x".to_string() };
            for _ in 0..i {
                inj = if inj == "x" { "Sum.inr x".to_string() } else { format!("Sum.inr ({inj})") };
            }
            format!("fun x => {inj}")
        })
        .collect();
    (fins.join(" ⊕ "), injections)
}

/// The module that re-exports the algebras with `k` atoms and lists their isomorphism classes.
fn atoms_file(k: usize, types: &[&TypeEntry]) -> String {
    let imports: String = types
        .iter()
        .map(|t| format!("public import Catalog.Atoms{k}.S{}N{}\n", t.symm.len(), t.nsymm.len()))
        .collect();
    let (index, _) = atoms_index(types);
    let part = |t: &TypeEntry| {
        let (s, n) = (t.symm.len(), t.nsymm.len());
        format!("fun i => ⟨{s}, ⟨{n}, rfl⟩, S{s}N{n}.cls i⟩")
    };
    let mut body = part(types[types.len() - 1]);
    for t in types[..types.len() - 1].iter().rev() {
        body = format!("Sum.elim ({})\n    ({body})", part(t));
    }
    let total: usize = types.iter().map(|t| t.algebras.len()).sum();
    format!(
        "{HEADER}
{imports}
/-!
# The integral relation algebras with {k} atom{}

This module collects the {total} algebra{} of the catalog with {k} atom{}, and lists their
isomorphism classes.
-/

@[expose] public section

namespace RACatalog.Atoms{k}

open Cslib.RelationAlgebra IntegralAtom

/-- The isomorphism classes of the algebras of the catalog with {k} atom{}, type by type in the
order of the catalog. -/
def cls : {index} → IsoClass.ofAtoms {k} :=
  {body}

end RACatalog.Atoms{k}
",
        if k == 1 { "" } else { "s" },
        if total == 1 { "" } else { "s" },
        if k == 1 { "" } else { "s" },
        if k == 1 { "" } else { "s" },
    )
}

/// The proof that the listing of the classes with `k` atoms is a bijection.
fn atoms_proof_file(k: usize, types: &[&TypeEntry]) -> String {
    let imports: String = types
        .iter()
        .map(|t| format!("public import Solution.Catalog.Atoms{k}.Symm{}Nsymm{}\n", t.symm.len(), t.nsymm.len()))
        .collect();
    let (_, injections) = atoms_index(types);
    let pattern = |x: &str| {
        if types.len() == 1 { x.to_string() } else { format!("({})", vec![x; types.len()].join(" | ")) }
    };
    let mut cases = String::new();
    for (a, t) in types.iter().enumerate() {
        for b in 0..types.len() {
            if a == b {
                let (s, n) = (t.symm.len(), t.nsymm.len());
                writeln!(
                    cases,
                    "  · exact congrArg ({})\n      (S{s}N{n}.cls_bijective.1 (IsoClass.sigma_mk_injective {s} {n} rfl h))",
                    injections[a]
                )
                .unwrap();
            } else {
                writeln!(
                    cases,
                    "  · exact absurd (congrArg Sigma.fst h) (show ({} : ℕ) ≠ {} by decide)",
                    t.symm.len(),
                    types[b].symm.len()
                )
                .unwrap();
            }
        }
    }
    let count = format!("IsoClass.card_ofAtoms_{}", NUMBERS[k]);
    format!(
        "{HEADER}
public import Catalog.Atoms{k}
public import Solution.Counts.Atoms{k}.Total
{imports}
/-!
# The catalog lists every algebra with {k} atom{} exactly once
-/

public section

namespace RACatalog.Atoms{k}

open Cslib Cslib.RelationAlgebra IntegralAtom

theorem cls_bijective : Function.Bijective cls := by
  have : Finite (IsoClass.ofAtoms {k}) :=
    Nat.finite_of_card_ne_zero (by rw [{count}]; decide)
  refine Function.Injective.bijective_of_nat_card_le ?_ (by simp [{count}])
  rintro {} {} h
{cases}
/-- Every finite integral relation algebra with {k} atom{} is isomorphic to the algebras of exactly
one class of the catalog. -/
theorem existsUnique_cls {{A : Type*}} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    {{s n : ℕ}} (hs : (symmetricDiversityAtoms A).ncard = s)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * n) (hk : 1 + s + 2 * n = {k}) :
    ∃! i, ∃ (g : Set (Cycle (Fin s) (Fin n))) (h : LawfulAtomStructure (ofCycles g)),
      cls i = ⟨s, ⟨n, hk⟩, ⟦⟨g, h⟩⟧⟩ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) :=
  IsoClass.existsUnique_of_bijective_ofAtoms cls cls_bijective hA hs hn hk

end RACatalog.Atoms{k}
",
        if k == 1 { "" } else { "s" },
        pattern("i"),
        pattern("j"),
        if k == 1 { "" } else { "s" },
    )
}

/// The root module of the trusted catalog.
fn catalog_file(modules: &[String], coverage: &str) -> String {
    let imports: String = modules.iter().map(|m| format!("public import {m}\n")).collect();
    format!(
        "{HEADER}
{imports}
/-!
# A catalog of finite integral relation algebras

Each module `Catalog.Atoms<k>.S<s>N<n>.RA<i>`, where the index `i` is padded with zeros to
{DIGITS} digits, defines the atom structure `RACatalog.S<s>N<n>.ra<i>` of one integral relation algebra
with `k = 1 + s + 2 * n` atoms, of which `s` are symmetric diversity atoms and `n` are pairs of
nonsymmetric atoms, together with its `LawfulAtomStructure` instance. The algebra itself is the
complex algebra of the atom structure.

The module `Catalog.Atoms<k>.S<s>N<n>` collects the algebras of one type and lists their
isomorphism classes as `RACatalog.S<s>N<n>.cls`, and `Catalog.Atoms<k>` does the same for the
algebras with `k` atoms as `RACatalog.Atoms<k>.cls`.

The algebras of each type are numbered as in Roger Maddux's *Relation Algebras* (2006), which is
the numbering used in the literature, and are given by their diversity cycles: a cycle
`(r, s, t)` means `t ≤ r * s`, and `~` is converse.

{coverage}

This library holds only definitions, so that statements about the catalog can be read without
the proofs: these are in `Solution.Catalog`. The files are generated by `certgen catalog` from
`certgen/catalog.json`.
-/
"
    )
}

/// The module of the solution that collects the proofs about the catalog.
fn catalog_proof_file(modules: &[String], undecided: &[String], tallies: &[String]) -> String {
    let status = format!(
        "{}\n\n{}",
        paragraph(&format!(
            "The numbers of algebras of each type that are proved representable, that are proved \
             not representable, and that have no proof are: {}.",
            tallies.join("; ")
        )),
        match undecided.split_last() {
            None => paragraph(
                "Every algebra that is settled in the literature recorded in `certgen/catalog.json` \
                 has a proof. The literature and Lean results are recorded separately."
            ),
            Some((last, rest)) => paragraph(&format!(
                "The other algebras that are settled in the literature recorded in \
                 `certgen/catalog.json` have a proof, and no certificate is known yet for {}{}{last}.",
                rest.join(", "),
                if rest.is_empty() { "" } else { " and " }
            )),
        }
    );
    let imports: String = modules.iter().map(|m| format!("public import {m}\n")).collect();
    format!(
        "{HEADER}
{imports}
/-!
# Proofs about the catalog of finite integral relation algebras

The catalog itself is the library `Catalog`. The module `Solution.Catalog.Atoms<k>.S<s>N<n>.RA<i>`
computes the mask of the cycles of one algebra, `RACatalog.S<s>N<n>.mask_ra<i>`, which is used to
compare isomorphism classes. For an algebra with a certificate it also proves
`RACatalog.S<s>N<n>.representable_ra<i>` or `RACatalog.S<s>N<n>.not_representable_ra<i>`: the
algebra is representable or not.

{status}

The listings `cls` of the catalog are bijections onto the isomorphism classes (`cls_bijective`),
so that every finite integral relation algebra is isomorphic to the algebras of exactly one
listed class (`existsUnique_cls`). These are proved in `Solution.Catalog.Atoms<k>.Symm<s>Nsymm<n>`
for each type, and in `Solution.Catalog.Atoms<k>.Total` for each number of atoms.

These files are generated by `certgen catalog` from `certgen/catalog.json`.
-/
"
    )
}

pub(crate) fn write_module(root: &Path, module: &str, text: &str) {
    for line in text.lines() {
        assert!(line.chars().count() <= 100, "line too long: {line}");
    }
    write_file(root.join(module.replace('.', "/")).with_extension("lean"), text);
}

fn write_file(path: PathBuf, text: &str) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, text).unwrap_or_else(|e| panic!("cannot write {}: {e}", path.display()));
}

fn write_challenge(root: &Path, s: usize, n: usize, index: usize, module: &str, status: Status) {
    let (prefix, negation) = match status {
        Status::Representable => ("", ""),
        Status::NonRepresentable => ("not_", "¬"),
        Status::Unproved => return,
    };
    let namespace = format!("RACatalog.S{s}N{n}");
    let theorem = format!("{prefix}representable_ra{index}");
    let challenge = format!("Challenges.{module}");
    let text = format!(
        "{HEADER}
public import {module}
public import Cslib.Foundations.RelationAlgebra.Representation

public section

namespace {namespace}

open Cslib.RelationAlgebra

theorem {theorem} : {negation}Representable (ComplexAlgebra ra{index}) := by
  sorry

end {namespace}
"
    );
    write_module(root, &challenge, &text);
    let config = serde_json::json!({
        "challenge_module": challenge,
        "solution_module": format!("Solution.{module}"),
        "theorem_names": [format!("{namespace}.{theorem}")],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    });
    let path = root.join("comparator_configs").join(module.replace('.', "/")).with_extension("json");
    write_file(path, &(serde_json::to_string_pretty(&config).unwrap() + "\n"));
}

/// A Markdown table of the numbers of algebras of each type with and without a proof in the
/// catalog, followed by the list of the algebras without one: `certgen status [catalog.json]`.
pub fn status(catalog_path: &Path) -> String {
    let catalog = Catalog::load(catalog_path);
    let mut out = String::from("| Type | Algebras | Proved | Unproved |\n|---|---:|---:|---:|\n");
    let mut totals = [0usize; 3];
    let mut lists = Vec::new();
    for entry in &catalog.types {
        let unproved: Vec<String> = entry
            .algebras
            .iter()
            .enumerate()
            .filter(|(_, alg)| alg.lean() == Status::Unproved)
            .map(|(i, _)| (i + 1).to_string())
            .collect();
        let name = format!("⟨1, {}, {}⟩", entry.symm.len(), entry.nsymm.len());
        let row = [entry.algebras.len(), entry.algebras.len() - unproved.len(), unproved.len()];
        writeln!(out, "| {name} | {} | {} | {} |", row[0], row[1], row[2]).unwrap();
        for (total, x) in totals.iter_mut().zip(row) {
            *total += x;
        }
        if !unproved.is_empty() {
            let head = format!("* {name}, {} of {}:", unproved.len(), entry.algebras.len());
            let words: Vec<String> = std::iter::once(head)
                .chain(unproved.iter().enumerate().map(|(i, x)| {
                    if i + 1 < unproved.len() { format!("{x},") } else { format!("{x}.") }
                }))
                .collect();
            lists.push(paragraph(&words.join(" ")).replace('\n', "\n  "));
        }
    }
    writeln!(out, "| **All** | **{}** | **{}** | **{}** |", totals[0], totals[1], totals[2]).unwrap();
    if lists.is_empty() {
        out.push_str("\nEvery algebra has a proof.\n");
    } else {
        out.push_str("\nThe algebras without a proof, by their numbers in their types:\n\n");
        for list in lists {
            writeln!(out, "{list}").unwrap();
        }
    }
    out
}

/// Write the Lean files of the catalog below `root`. Existing files are overwritten, and no file
/// is deleted.
pub fn generate(root: &Path, catalog_path: &Path) {
    let catalog = Catalog::load(catalog_path);
    for entry in &catalog.types {
        check(entry);
    }
    let (mut proofs, mut undecided, mut tallies) = (Vec::new(), Vec::new(), Vec::new());
    let mut count = 0;
    for entry in &catalog.types {
        let (s, n, total) = (entry.symm.len(), entry.nsymm.len(), entry.algebras.len());
        let k = 1 + s + 2 * n;
        for index in 1..=total {
            let module = module_name(s, n, index);
            let alg = &entry.algebras[index - 1];
            if alg.disagrees() {
                eprintln!("warning: the certificate of algebra {index} of type ({s}, {n}) contradicts the literature");
            }
            write_module(root, &module, &algebra_file(entry, index));
            count += 1;
            write_module(root, &format!("Solution.{module}"), &algebra_proof_file(entry, index));
            write_challenge(root, s, n, index, &module, alg.lean());
            if let Some(Cert::Bounded { data }) = &alg.cert {
                let name = format!("${index}_{{{total}}}$");
                let namespace = format!("RACatalog.S{s}N{n}");
                for (part, text) in crate::bounded::files(&module, &namespace, &name, index, data) {
                    write_module(root, &part, &text);
                }
            }
            if let Some(Cert::Chunks { automorphisms, sizes, lemmas }) = &alg.cert {
                let name = format!("${index}_{{{total}}}$");
                let namespace = format!("RACatalog.S{s}N{n}");
                for (part, text) in chunk_files(&module, &namespace, &name, index, automorphisms, sizes, lemmas) {
                    write_module(root, &part, &text);
                }
            }
            let settled = matches!(alg.literature, Literature::Representable | Literature::NonRepresentable);
            if alg.cert.is_none() && settled {
                undecided.push(format!("${index}_{{{total}}}$ ({} in the literature)", alg.literature.as_str()));
            }
        }
        let count_of = |status: Status| entry.algebras.iter().filter(|alg| alg.lean() == status).count();
        tallies.push(format!(
            "⟨1, {s}, {n}⟩: {}, {} and {}",
            count_of(Status::Representable),
            count_of(Status::NonRepresentable),
            count_of(Status::Unproved)
        ));
        write_module(root, &format!("Catalog.Atoms{k}.S{s}N{n}"), &type_file(entry));
        write_module(root, &format!("Solution.Catalog.Atoms{k}.Symm{s}Nsymm{n}"), &type_proof_file(entry));
        proofs.push(format!("Solution.Catalog.Atoms{k}.Symm{s}Nsymm{n}"));
        println!("type ({s}, {n}): {total} algebras, associative and pairwise non-isomorphic");
    }
    // the modules of each number of atoms, in the order of the catalog; the classes with `k` atoms
    // are listed only when the catalog has every type with `k` atoms
    let mut atoms: Vec<usize> = Vec::new();
    for entry in &catalog.types {
        let k = 1 + entry.symm.len() + 2 * entry.nsymm.len();
        if !atoms.contains(&k) {
            atoms.push(k);
        }
    }
    let (mut roots, mut complete, mut partial) = (Vec::new(), Vec::new(), Vec::new());
    for &k in &atoms {
        let types: Vec<&TypeEntry> =
            catalog.types.iter().filter(|t| 1 + t.symm.len() + 2 * t.nsymm.len() == k).collect();
        if types.len() == (k - 1) / 2 + 1 {
            write_module(root, &format!("Catalog.Atoms{k}"), &atoms_file(k, &types));
            roots.push(format!("Catalog.Atoms{k}"));
            complete.push(k);
            write_module(root, &format!("Solution.Catalog.Atoms{k}.Total"), &atoms_proof_file(k, &types));
            proofs.push(format!("Solution.Catalog.Atoms{k}.Total"));
        } else {
            for t in types {
                let (s, n) = (t.symm.len(), t.nsymm.len());
                roots.push(format!("Catalog.Atoms{k}.S{s}N{n}"));
                partial.push(format!("⟨1, {s}, {n}⟩"));
            }
        }
    }
    let mut coverage = format!(
        "The catalog currently has all the algebras with {} atoms",
        complete.iter().map(|k| k.to_string()).collect::<Vec<_>>().join(", ")
    );
    if !partial.is_empty() {
        write!(coverage, ", and those of the type{} {}", if partial.len() == 1 { "" } else { "s" }, partial.join(", "))
            .unwrap();
    }
    coverage.push('.');
    assert!(
        catalog.types.iter().all(|t| t.columns.is_some() && t.source.is_some()),
        "a type has no `columns` or no `source`"
    );
    let mut coverage = paragraph(&coverage);
    write!(
        coverage,
        "\n\n{}",
        paragraph(
            "The lists are computed by `certgen enumerate`, in the order of Maddux's tables. A \
             table has one column for each potential diversity cycle of the type. Each labelled \
             algebra has a number, whose binary digit `j` records whether it has the cycle of \
             column `j`, and the table lists for each isomorphism class the labelling with the \
             least number, in increasing order of these numbers. The computed lists agree on \
             every row with the tables of Maddux's *Finite integral relation algebras* (2006), \
             which consists of excerpts of the book."
        )
    )
    .unwrap();
    write_module(root, "Catalog", &catalog_file(&roots, &coverage));
    write_module(root, "Solution.Catalog", &catalog_proof_file(&proofs, &undecided, &tallies));
    println!("wrote {count} algebras to Catalog/ and their proofs to Solution/Catalog/");
}
