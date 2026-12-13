//! Searches that take too long to be tried on every algebra, and are run by `certify` only for
//! the algebras whose field `search` in `catalog.json` names them, as `"<name> <parameters>"`:
//!
//! * `refine <split> [key=value ...]`: a refinement with a local strategy whose atoms are split as
//!   given, in the notation `s.n,s.n,...` of `refine.rs`, with cycles found by a SAT solver; the
//!   optional words set options of the search (`maxcores=1`, see `refine::parse_options`).
//! * `cayley <group>`: a colouring of a group of `cayley::groups` (by its name there) found with a
//!   SAT solver; `orbit Z<n> <u>[,<v>]`: a colouring of the integers modulo `n` constant on the
//!   orbits of multiplication by the units `u`, `v`; `orbit GF<q> <index>`: a colouring of the
//!   field of order `q` by unions of cosets of the subgroup of that index of the units (see
//!   `cayley.rs`).
//! * `cage8`, `fibered-quadric`: finite representations by two combinatorial constructions, the
//!   distances in the line graph of Tutte's 8-cage (45 points) and the elliptic quadric Q-(5,2)
//!   with fibres F3^2 (243 points), see `named.rs`.
//! * `patches <n> [skip]`: patches of at most `n` points attached to the pair of the cycle, on the
//!   atoms of the algebra, with the demands kept witnessed found by iteration; with `skip`, each
//!   may skip the pair of an old witness of its cycle (see `patches.rs`).
//! * `factor-cycles`: witness bundles from a small piece, for four symmetric diversity atoms with
//!   one missing ordered factorization (see `factor_cycles.rs`).
//! * `factor-polar`: a colouring of the integers modulo 156 by orbits of a subgroup of the units
//!   (see `factor_polar.rs`).
//! * `quads [rounds]`: rules that add one point and keep a class of four-point networks, found
//!   by a SAT solver in at most `rounds` rounds (see `quads.rs`).
//! * `classes <n>`: a dense linear order divided into exactly `n` dense classes (see
//!   `certify.rs`).
//! * `bounded <name>`: the certificate of the kind `bounded` whose data is in the file
//!   `catalog.bounded/<name>.json` (see `bounded.rs`), after its propositional proofs replay.
//! * `orders <n> [<n1>x<n2>x...]`: two independent dense orders divided into exactly `n` dense
//!   classes; with a product of cyclic groups of order `n`, only matrices invariant under its
//!   translations.

use crate::catalog::{Algebra, Cert};
use crate::certify::Known;

/// The certificate found by the search `search` for the algebra, if any.
pub fn find(alg: &Algebra, search: &str, _known: &Known) -> Option<Cert> {
    let (name, params) = search.split_once(' ').unwrap_or((search, ""));
    match name {
        "refine" => {
            let words: Vec<&str> = params.split_whitespace().collect();
            let split = crate::refine::parse_split(words[0]);
            match crate::refine::search(alg, &split, &crate::refine::parse_options(&words[1..])).0 {
                crate::refine::Outcome::Found(cert) => Some(cert),
                _ => None,
            }
        }
        "cayley" | "orbit" => crate::cayley::find(alg, search),
        "cage8" | "fibered-quadric" => crate::named::find(alg, search),
        "factor-cycles" => crate::factor_cycles::find(alg),
        "factor-polar" => crate::factor_polar::find(alg),
        "quads" => crate::quads::search(alg, params.trim().parse().unwrap_or(QUADS_ROUNDS)),
        "patches" => {
            let mut words = params.split_whitespace();
            let most = words.next().and_then(|x| x.parse().ok()).expect("a number of points");
            crate::patches::search(alg, most, 12, words.next() == Some("skip"), false)
        }
        "classes" => crate::certify::find_classes_exactly(alg, params.trim().parse().expect("a number of classes")),
        "orders" => {
            let mut words = params.split_whitespace();
            let m = words.next().and_then(|x| x.parse().ok()).expect("a number of classes");
            let group: Option<Vec<usize>> =
                words.next().map(|g| g.split('x').map(|x| x.parse().expect("a group")).collect());
            crate::certify::find_orders_exactly(alg, m, group.as_deref())
        }
        "bounded" => crate::bounded::find(alg, params.trim(), &crate::catalog::mask_literal(alg)),
        _ => panic!("unknown search {search}"),
    }
}

/// The default number of rounds of the search `quads`.
pub const QUADS_ROUNDS: usize = 200;

/// The kind of a certificate, as it is named in the catalog.
pub fn kind(cert: &Cert) -> &'static str {
    match cert {
        Cert::Table { .. } => "table",
        Cert::Strategy { .. } => "strategy",
        Cert::Refinement { .. } => "refinement",
        Cert::Valuation { .. } => "valuation",
        Cert::Tree { .. } => "tree",
        Cert::Node { .. } => "node",
        Cert::Level { .. } => "level",
        Cert::Circle { .. } => "circle",
        Cert::Classes { .. } => "classes",
        Cert::Orders { .. } => "orders",
        Cert::Model { .. } => "model",
        Cert::Obstruction { .. } => "obstruction",
        Cert::Ultrametric { .. } => "ultrametric",
        Cert::Patches { .. } => "patches",
        Cert::Quads { .. } => "quads",
        Cert::Refutation { .. } => "refutation",
        Cert::Lemmas { .. } => "lemmas",
        Cert::Chunks { .. } => "chunks",
        Cert::Subalgebra { .. } => "subalgebra",
        Cert::Extension { .. } => "extension",
        Cert::Bounded { .. } => "bounded",
    }
}
