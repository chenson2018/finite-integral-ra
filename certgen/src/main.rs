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
//! `certgen refine ...` and its variants search for refinements with a local strategy of a given
//! split of the atoms (see `refine.rs`). `certgen traces <S<s>N<n>/<index>> <repo-root> [total]`
//! writes the modules of the trace certificates of one algebra alone (see `traces.rs`); `certgen
//! catalog` writes them with the other modules of its certificate of the kind `bounded`.

mod bounded;
mod catalog;
mod cayley;
mod certify;
mod contract;
mod game;
mod leaf;
mod lean;
mod literature;
mod named;
mod factor_cycles;
mod factor_polar;
mod patches;
mod quads;
mod pebbles;
mod slowgame;
mod problem;
mod refine;
mod ra79;
mod blocks;
mod network;
mod ra760;
mod ra771;
mod ra1048;
mod ra1300;
mod slow;
mod row;
mod symm;
mod sys;
mod traces;
mod tree;

use std::path::PathBuf;

/// The arguments without a last one that names a file `catalog.json`, and the catalog file: that
/// one, or the default.
fn split_catalog(args: &[String]) -> (Vec<String>, PathBuf) {
    match args.last() {
        Some(last) if last.ends_with("catalog.json") => (args[..args.len() - 1].to_vec(), PathBuf::from(last)),
        _ => (args.to_vec(), catalog::default_path()),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.get(1).map(String::as_str) == Some("blocks") {
        if let Err(err) = blocks::run(&args[2..]) {
            eprintln!("certgen blocks: {err:#}");
            std::process::exit(1);
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("ra760") {
        if let Err(err) = ra760::run(&args[2..]) {
            eprintln!("certgen ra760: {err:#}");
            std::process::exit(1);
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("ra771") {
        if let Err(err) = ra771::run(&args[2..]) {
            eprintln!("certgen ra771: {err:#}");
            std::process::exit(1);
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("ra1048") {
        if let Err(err) = ra1048::run(&args[2..]) {
            eprintln!("certgen ra1048: {err:#}");
            std::process::exit(1);
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("ra1300") {
        if let Err(err) = ra1300::run(&args[2..]) {
            eprintln!("certgen ra1300: {err:#}");
            std::process::exit(1);
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("ra79") {
        if let Err(err) = ra79::run(&args[2..]) {
            eprintln!("certgen ra79: {err:#}");
            std::process::exit(1);
        }
        return;
    }
    if args.len() >= 6 && args[1] == "plan" {
        lean::plan(args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap(), args[5].parse().unwrap());
        return;
    }
    if args.len() >= 5 && args[1] == "ops" {
        lean::ops(args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap(), args.get(5).map(|x| x.parse().unwrap()).unwrap_or(0));
        return;
    }
    if args.len() >= 7 && args[1] == "bounded-boards" {
        // certgen bounded-boards <s> <n> <index> <data-name> <repo-root> [board...]: write the
        // modules of some boards of a certificate of the kind `bounded`, to measure them alone
        // (with `all`: all its modules).
        let (s, n, index): (usize, usize, usize) = (args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap());
        let module = format!("Catalog.Atoms5.S{s}N{n}.RA{index:04}");
        let name = format!("${index}$");
        let files = if args.get(7).map(|a| a.as_str()) == Some("all") {
            bounded::files(&module, &format!("RACatalog.S{s}N{n}"), &name, index, &args[5])
        } else {
            bounded::board_modules(&module, &format!("RACatalog.S{s}N{n}"), &name, index, &args[5], &args[7..])
        };
        for (part, text) in files {
            catalog::write_module(&PathBuf::from(&args[6]), &part, &text);
        }
        return;
    }
    if args.len() >= 4 && args[1] == "traces" {
        traces::main(&args[2..]);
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
    if args.len() >= 8 && args[1] == "gametest" {
        slowgame::test(&args[2..]);
        return;
    }
    if args.len() >= 6 && args[1] == "game" {
        pebbles::one(&args[2..]);
        return;
    }
    if args.len() >= 3 && args[1] == "pebbles" {
        let path = args.get(3).map(PathBuf::from).unwrap_or_else(catalog::default_path);
        pebbles::survey(&path, args[2].parse().unwrap());
        return;
    }
    if args.len() >= 6 && args[1] == "refine" {
        let (rest, path) = split_catalog(&args[2..]);
        refine::main_one(&rest, &path);
        return;
    }
    if args.len() >= 6 && args[1] == "refine-brute" {
        let (rest, path) = split_catalog(&args[2..]);
        refine::main_brute(&rest, &path);
        return;
    }
    if args.len() >= 6 && args[1] == "refine-splits" {
        let (rest, path) = split_catalog(&args[2..]);
        refine::main_splits(&rest, &path);
        return;
    }
    if args.len() >= 5 && args[1] == "refine-lean" {
        let (rest, path) = split_catalog(&args[2..]);
        refine::main_lean(&rest, &path);
        return;
    }
    if args.len() >= 8 && args[1] == "refine-sweep" {
        let (rest, path) = split_catalog(&args[2..]);
        refine::main_sweep(&rest, &path);
        return;
    }
    if args.len() >= 5 && args[1] == "patches" {
        // `certgen patches <s> <n> <index> [most] [skip] [catalog.json]`: the search for patches of
        // `patches.rs` for one algebra, printed as an entry of `patches.json`
        let (args, path) = split_catalog(&args);
        let (s, n, index): (usize, usize, usize) = (args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap());
        let most = args.get(5).map_or(3, |x| x.parse().unwrap());
        let skipping = args.get(6).is_some_and(|x| x == "skip");
        let catalog = catalog::Catalog::load(&path);
        let entry = catalog.types.iter().find(|t| t.symm.len() == s && t.nsymm.len() == n).expect("no such type");
        let alg = catalog::Algebra::new(&entry.symm, &entry.nsymm, &entry.algebras[index - 1].cycles);
        // `CERTGEN_PATCH_HARD=cab,cab,...`: demands kept witnessed from the start (experiments)
        let hard = std::env::var("CERTGEN_PATCH_HARD")
            .map(|v| {
                v.split(',')
                    .map(|w| {
                        let d: Vec<usize> = w.chars().map(|ch| ch.to_digit(36).unwrap() as usize).collect();
                        (d[0], d[1], d[2])
                    })
                    .collect()
            })
            .unwrap_or_default();
        match patches::search_from(&alg, most, 12, skipping, true, hard) {
            Some(cert) => println!("{}", patches::entry_json(s, n, index, &cert)),
            None => println!("none"),
        }
        return;
    }
    if args.len() >= 5 && args[1] == "quads" {
        // `certgen quads <s> <n> <index> [rounds] [catalog.json]`: the search of `quads.rs` for one
        // algebra, printed as a catalog certificate
        let (args, path) = split_catalog(&args);
        let (s, n, index): (usize, usize, usize) = (args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap());
        let rounds = args.get(5).map_or(slow::QUADS_ROUNDS, |x| x.parse().unwrap());
        let catalog = catalog::Catalog::load(&path);
        let entry = catalog.types.iter().find(|t| t.symm.len() == s && t.nsymm.len() == n).expect("no such type");
        let alg = catalog::Algebra::new(&entry.symm, &entry.nsymm, &entry.algebras[index - 1].cycles);
        match quads::search(&alg, rounds) {
            Some(catalog::Cert::Quads { description, quartets, rules }) => println!(
                "{}",
                serde_json::json!({"symm": s, "nsymm": n, "index": index, "kind": "quads",
                    "certificate": {"description": description, "quartets": quartets, "rules": rules}})
            ),
            _ => println!("none"),
        }
        return;
    }
    if args.len() >= 3 && args[1] == "patches-check" {
        // `certgen patches-check <certificates.json> [catalog.json]`: the Rust check of each
        // certificate of kind `patches` of a file in the format of `patches.json`
        let (args, path) = split_catalog(&args);
        let catalog = catalog::Catalog::load(&path);
        let text = std::fs::read_to_string(&args[2]).expect("certificates file");
        let entries: Vec<serde_json::Value> = serde_json::from_str(&text).expect("a JSON list");
        for e in entries {
            if e["kind"] != "patches" {
                continue;
            }
            let (s, n, index) = (e["symm"].as_u64().unwrap() as usize, e["nsymm"].as_u64().unwrap() as usize, e["index"].as_u64().unwrap() as usize);
            let entry = catalog.types.iter().find(|t| t.symm.len() == s && t.nsymm.len() == n).expect("no such type");
            let alg = catalog::Algebra::new(&entry.symm, &entry.nsymm, &entry.algebras[index - 1].cycles);
            let cert = catalog::patches_cert(e["certificate"].clone());
            println!("{s} {n} {index}: {}", patches::explain(&alg, &cert));
        }
        return;
    }
    if args.len() >= 5 && args[1] == "patches-adapt" {
        // `certgen patches-adapt <s> <n> <index> [catalog.json]`: the certificates of
        // `patches.json` of the same type, under the automorphisms of the atoms, adapted to one
        // algebra (`patches::adapt`)
        let (args, path) = split_catalog(&args);
        let (s, n, index): (usize, usize, usize) = (args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap());
        let catalog = catalog::Catalog::load(&path);
        let entry = catalog.types.iter().find(|t| t.symm.len() == s && t.nsymm.len() == n).expect("no such type");
        let alg = catalog::Algebra::new(&entry.symm, &entry.nsymm, &entry.algebras[index - 1].cycles);
        for (s2, n2, i2, source, cert) in patches::stored(&catalog) {
            if (s2, n2) != (s, n) {
                continue;
            }
            for perm in catalog::automorphisms(s, n) {
                match patches::adapt(&alg, &source, &cert, &perm) {
                    Some(c) => {
                        println!("{}", patches::entry_json(s, n, index, &c));
                        return;
                    }
                    None => eprintln!("from {i2} by {perm:?}: no"),
                }
            }
        }
        println!("none");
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
             certgen blocks <repo-root> [--write]\n       certgen ra760 <repo-root> [--write]\n       certgen ra771 <repo-root> [--write]\n       certgen ra1048 <repo-root> [--write]\n       certgen ra1300 <repo-root> [--write]\n       certgen ra79 <repo-root> [--out <directory> | --from <directory>] [--write]\n       certgen catalog <repo-root> [catalog.json]\n       certgen certify [--redo | --redo-all] [catalog.json]\n       \
             certgen enumerate [catalog.json]\n       certgen literature [catalog.json] [literature.json]\n       certgen status [catalog.json]\n       certgen pebbles <pebbles> [catalog.json]\n       \
             certgen refine <s> <n> <index> <split> [--seconds T] [--out file] [catalog.json]\n       \
             certgen refine-splits <s> <n> <index> <atoms> [catalog.json]\n       \
             certgen refine-brute <s> <n> <index> <split> [catalog.json]\n       \
             certgen refine-sweep <list> <dmin> <dmax> <seconds> <log> <certs.json> [catalog.json]\n       \
             certgen refine-lean <certs.json> <position> <out.lean> [catalog.json]"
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
