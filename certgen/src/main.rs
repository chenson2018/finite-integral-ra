//! Certificate generator for the counts of finite integral relation algebras.
//!
//! `certgen gen <s> <n> <repo-root> [bmax]` writes the Lean certificate files for the count of
//! isomorphism classes with `s` symmetric and `n` pairs of nonsymmetric diversity atoms.
//!
//! The count is obtained by Burnside's lemma: for one representative `sigma` of each conjugacy
//! class of the symmetry group of the atoms, we count the lawful cycle sets fixed by `sigma` as
//! models of a Boolean formula whose variables are the orbits of diversity triples under the
//! Peircean transformations and `sigma`. The model count is a sum of "leaves": for each
//! assignment `alpha` of the high variables, the number of assignments of the low `b` variables
//! satisfying the formula, which the Lean kernel recomputes with truth tables on big naturals.
//!
//! `certgen catalog <repo-root> [catalog.json]` writes the Lean files of the catalog of small
//! integral relation algebras from `catalog.json` (see `catalog.rs`), and
//! `certgen certify [--redo] [catalog.json]` searches for the certificates of representability and
//! non-representability that are stored in that file (see `certify.rs`).
//! `certgen enumerate [catalog.json]` computes the algebras of the types whose order is that of a
//! table of Maddux's book (see `catalog.rs`), and `certgen literature [catalog.json]
//! [literature.json]` records what the literature says about representability (see
//! `literature.rs`). `certgen status [catalog.json]` prints the table of progress of the README.

mod catalog;
mod certify;
mod contract;
mod game;
mod leaf;
mod lean;
mod literature;
mod pebbles;
mod problem;
mod row;
mod symm;
mod sys;
mod tree;

use std::path::PathBuf;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() >= 6 && args[1] == "plan" {
        lean::plan(args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap(), args[5].parse().unwrap());
        return;
    }
    if args.len() >= 5 && args[1] == "ops" {
        lean::ops(args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap(), args.get(5).map(|x| x.parse().unwrap()).unwrap_or(0));
        return;
    }
    if args.len() >= 3 && args[1] == "catalog" {
        let path = args.get(3).map(PathBuf::from).unwrap_or_else(catalog::default_path);
        catalog::generate(&PathBuf::from(&args[2]), &path);
        return;
    }
    if args.len() >= 2 && args[1] == "enumerate" {
        catalog::enumerate(&args.get(2).map(PathBuf::from).unwrap_or_else(catalog::default_path));
        return;
    }
    if args.len() >= 2 && args[1] == "status" {
        print!("{}", catalog::status(&args.get(2).map(PathBuf::from).unwrap_or_else(catalog::default_path)));
        return;
    }
    if args.len() >= 2 && args[1] == "literature" {
        let path = args.get(2).map(PathBuf::from).unwrap_or_else(catalog::default_path);
        let sources = args.get(3).map(PathBuf::from).unwrap_or_else(literature::default_path);
        literature::run(&path, &sources);
        return;
    }
    if args.len() >= 3 && args[1] == "pebbles" {
        let path = args.get(3).map(PathBuf::from).unwrap_or_else(catalog::default_path);
        pebbles::survey(&path, args[2].parse().unwrap());
        return;
    }
    if args.len() >= 2 && args[1] == "certify" {
        let all = args[2..].iter().any(|a| a == "--redo-all");
        let redo = all || args[2..].iter().any(|a| a == "--redo");
        let path = args[2..].iter().find(|a| !a.starts_with("--redo")).map(PathBuf::from);
        certify::run(&path.unwrap_or_else(catalog::default_path), redo, all);
        return;
    }
    if args.len() < 5 || args[1] != "gen" {
        eprintln!(
            "usage: certgen gen <s> <n> <repo-root> [bmax]\n       certgen plan <s> <n> <bmin> <bmax>\n       \
             certgen catalog <repo-root> [catalog.json]\n       certgen certify [--redo | --redo-all] [catalog.json]\n       \
             certgen enumerate [catalog.json]\n       certgen literature [catalog.json] [literature.json]\n       certgen status [catalog.json]\n       certgen pebbles <pebbles> [catalog.json]"
        );
        std::process::exit(2);
    }
    let s: usize = args[2].parse().unwrap();
    let n: usize = args[3].parse().unwrap();
    let root = PathBuf::from(&args[4]);
    // 22 is the value used for all committed certificates.
    let bmax: usize = args.get(5).map(|x| x.parse().unwrap()).unwrap_or(22);
    lean::generate(s, n, &root, bmax);
}
