//! The catalog of small integral relation algebras.
//!
//! `certgen catalog <repo-root> [catalog.json]` writes the library `Catalog`, with one Lean file
//! per algebra under `Catalog/` and the listings of their isomorphism classes, and the proofs
//! about it under `Solution/Catalog/`: whether each algebra is representable, and that the
//! listings are bijections.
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
//! An algebra can have a field `pebbles`, a number more than 6: `certify` then searches for a
//! refutation by lemmas of this algebra with up to that many pebbles, that is with networks of up
//! to one point less, by the game of `game.rs`. `certgen pebbles` finds the algebras for which
//! this succeeds.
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
    /// A model that a Lean file gives for this one algebra, by its name.
    Model { name: String },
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
    pub cert: Option<Cert>,
}

impl Entry {
    /// What the certificate proves in the Lean catalog.
    pub fn lean(&self) -> Status {
        match self.cert {
            Some(Cert::Refutation { .. } | Cert::Lemmas { .. } | Cert::Chunks { .. } | Cert::Subalgebra { .. }) => {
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
    table: Option<RawTable>,
    strategy: Option<RawStrategy>,
    refinement: Option<RawRefinement>,
    valuation: Option<RawValuation>,
    tree: Option<RawStrategy>,
    node: Option<RawStrategy>,
    level: Option<RawStrategy>,
    circle: Option<RawCircle>,
    model: Option<RawModel>,
    subalgebra: Option<RawSubalgebra>,
    extension: Option<RawExtension>,
    refutation: Option<RawRefutation>,
    lemmas: Option<RawLemmas>,
    chunks: Option<RawChunks>,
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
struct RawModel {
    name: String,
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
            raw.model.map(|c| Cert::Model { name: c.name }),
            raw.refutation.map(|c| Cert::Refutation { steps: c.steps }),
            raw.lemmas.map(|c| Cert::Lemmas { lemmas: c.lemmas }),
            raw.chunks.map(|c| Cert::Chunks { automorphisms: c.automorphisms, sizes: c.sizes, lemmas: c.lemmas }),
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
fn lemma_json(l: &Lemma) -> String {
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
        let catalog: Catalog = serde_json::from_str(&text)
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
    /// group of table rows or of steps per line.
    pub fn dump(&self, path: &Path) {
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
            for alg in &entry.algebras {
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
                        Cert::Model { name } => ("model", vec![format!("\"name\": {}", quote(name))], "", vec![]),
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
                    lines.push(format!(
                        "          \"{kind}\": {{\n            {}\n          }}",
                        fields.join(",\n            ")
                    ));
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
    }
}

/// An integral atom structure, with atoms coded by numbers as in the Lean development: `0` is
/// the identity atom, followed by the symmetric atoms, followed by the nonsymmetric atoms, each
/// directly followed by its converse.
pub struct Algebra {
    pub names: Vec<String>,
    /// The number of atoms.
    pub k: usize,
    pub conv: Vec<usize>,
    cycles: Vec<bool>,
}

impl Algebra {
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

    fn associative(&self) -> bool {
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
                .map(|cycles| Entry { cycles, literature: Literature::NotFound, reference: None, pebbles: None, cert: None })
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
            let digits: Vec<String> = row.chars().map(|c| c.to_string()).collect();
            format!("[{}]", wrap(&digits, "      "))
        })
        .collect::<Vec<_>>()
        .join(",\n     ")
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
                // a copy in base 8: the position of the lemma, the automorphism, the point that
                // goes to the witness, and the points of the copy, the last one first, filled
                // up to eight digits
                let copies: Vec<String> = distinct
                    .iter()
                    .map(|r| {
                        assert!(r[1] < 8 && r.len() <= 10 && r[2..].iter().all(|&x| x < 8));
                        let witness: Vec<usize> = (0..r.len() - 2).filter(|&x| r[2 + x] == l.net.len()).collect();
                        assert_eq!(witness.len(), 1, "a copy that does not contain the witness once");
                        let points: String = (0..8).rev().map(|x| r.get(2 + x).map_or('0', |&p| (b'0' + p as u8) as char)).collect();
                        format!("0o{:o}{}{}{points}", imports.iter().position(|&t| t == r[0]).unwrap(), r[1], witness[0])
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
        let imported: String = prev.iter().map(|p| format!("public import Solution.{module}.Part{p}\n")).collect();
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
  IntegralAtom.dead_of_checkChunk _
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

fn certificate(cert: &Option<Cert>, name: &str, index: usize, own: &str) -> (String, String) {
    let (module, theorem): (&str, String) = match cert {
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
                None => format!("which comes from a colouring of the group `{group}`"),
            };
            (
                "Solution.Theory.FiniteRep",
                format!(
                    "
/-- The algebra {name} is representable: the table is a representation on {points}, {origin}. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_table
    [{}]
    (by decide +kernel)
",
                    rows_text(rows)
                ),
            )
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
        Some(Cert::Model { name: model }) => {
            assert_eq!(model, "weighted-tree", "unknown model");
            (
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
            )
        }
        Some(Cert::Strategy { rows }) => (
            "Solution.Theory.Strategy",
            format!(
                "
/-- The algebra {name} is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_strategy
    [{}]
    (by decide +kernel)
",
                rows_text(rows)
            ),
        ),
        Some(Cert::Refinement { description, symm, nsymm, cycles, map, rows }) => {
            let doc = paragraph(&format!(
                "/-- A refinement of the atom structure of {name}: the atom structure of {description}. -/"
            ));
            (
                "Solution.Theory.Refinement",
                format!(
                    "
{doc}
abbrev ra{index}Refinement :
    AtomStructure (IntegralAtom (Fin {}) (Fin {})) :=
  {}

instance : LawfulAtomStructure ra{index}Refinement := by integral_cycles_lawful

/-- The algebra {name} is representable: the list maps the atoms of `ra{index}Refinement` onto its
atoms, and the table is a local strategy for `ra{index}Refinement`, which gives a representation on
a countable set. -/
theorem representable_ra{index} : Representable (ComplexAlgebra ra{index}) :=
  IntegralAtom.representable_of_refinement
    (inferInstance : LawfulAtomStructure ra{index}Refinement)
    [{}]
    [{}]
    (by decide +kernel) (by decide +kernel)
",
                    symm.len(),
                    nsymm.len(),
                    structure_term(symm, nsymm, cycles),
                    map.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "),
                    rows_text(rows)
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
        let Some(len) = rest[start..].find(" -/\n") else { break };
        let doc = &rest[start + 4..start + len];
        let words: Vec<&str> = doc.split_whitespace().collect();
        out.push_str(&rest[..start]);
        out.push_str(&paragraph(&format!("/-- {} -/", words.join(" "))));
        out.push('\n');
        rest = &rest[start + len + 4..];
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
    let (module, theorem) = certificate(&alg.cert, &name, index, &module_name(s, n, index));
    let import = if alg.cert.is_some() { format!("public import {module}\n") } else { String::new() };
    let title = match alg.lean() {
        Status::NonRepresentable => " is not representable",
        Status::Representable => " is representable",
        Status::Unproved => "",
    };
    let mask = mask_literal(&Algebra::new(&entry.symm, &entry.nsymm, &alg.cycles));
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

const NUMBERS: [&str; 10] =
    ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine"];

/// The mask of the cycles of an atom structure, as in `IntegralAtom.cycleCode`: bit
/// `(a * k + b) * k + c` is set when `(a, b, c)` is a cycle.
fn mask_literal(alg: &Algebra) -> String {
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
                 has a proof, and the others have none."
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

fn write_module(root: &Path, module: &str, text: &str) {
    for line in text.lines() {
        assert!(line.chars().count() <= 100, "line too long: {line}");
    }
    let mut path = root.to_path_buf();
    for part in module.split('.') {
        path.push(part);
    }
    path.set_extension("lean");
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, text).unwrap_or_else(|e| panic!("cannot write {}: {e}", path.display()));
}

/// A Markdown table of the numbers of algebras of each type by what the literature says and by
/// whether the catalog has a proof: `certgen status [catalog.json]`.
pub fn status(catalog_path: &Path) -> String {
    let catalog = Catalog::load(catalog_path);
    let columns = ["settled", "open", "not-found"];
    let mut out = String::from("| Type | Algebras |");
    for column in columns {
        write!(out, " {column}, proved | {column}, unproved |").unwrap();
    }
    out.push_str("\n|---|---:|---:|---:|---:|---:|---:|---:|\n");
    let mut totals = [0usize; 7];
    for entry in &catalog.types {
        let mut row = [0usize; 7];
        row[0] = entry.algebras.len();
        for alg in &entry.algebras {
            let column = match alg.literature {
                Literature::Representable | Literature::NonRepresentable => 0,
                Literature::Open => 1,
                Literature::NotFound => 2,
            };
            row[1 + 2 * column + usize::from(alg.lean() == Status::Unproved)] += 1;
        }
        let cells: Vec<String> = row.iter().map(|x| x.to_string()).collect();
        writeln!(out, "| ⟨1, {}, {}⟩ | {} |", entry.symm.len(), entry.nsymm.len(), cells.join(" | ")).unwrap();
        for (total, x) in totals.iter_mut().zip(row) {
            *total += x;
        }
    }
    let cells: Vec<String> = totals.iter().map(|x| format!("**{x}**")).collect();
    writeln!(out, "| **All** | {} |", cells.join(" | ")).unwrap();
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
