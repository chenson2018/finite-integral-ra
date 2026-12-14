//! Shared reduction and Lean output for finite network games.
use anyhow::{ensure, Result};
use std::{fs, path::Path};

mod output;
pub(crate) mod positions;
mod reduce;

pub(crate) struct Stage<'a> {
    pub name: &'a str,
    pub import: &'a str,
    pub prior: Option<&'a str>,
    pub conclusion: &'a str,
}

pub(crate) fn run(
    args: &[String],
    number: usize,
    table: [[u8; 5]; 5],
    stages: &[Stage],
    mut generate: impl FnMut(&str, &mut dyn FnMut(&str)),
) -> Result<()> {
    let usage = format!("usage: certgen ra{number} <repo-root> [--write]");
    let Some((root, opts)) = args.split_first() else {
        anyhow::bail!(usage)
    };
    let dir = Path::new(root).join(format!("Solution/Theory/RA{number}"));
    ensure!(dir.join("Game.lean").is_file(), "expected repository root");
    let write = match opts {
        [] => false,
        [s] if s == "--write" => true,
        _ => anyhow::bail!(usage),
    };
    for stage in stages {
        let mut reducer = reduce::Reducer::new(table);
        generate(stage.name, &mut |s| reducer.push(s));
        let steps = reducer.finish();
        let mut files = Vec::new();
        output::modules(number, stage, &steps, |name, text| files.push((name, text)));
        for (name, text) in files {
            let path = dir.join(format!("{name}.lean"));
            if write {
                fs::write(&path, text)?;
            } else {
                ensure!(
                    fs::read_to_string(&path)? == text,
                    "{} differs",
                    path.display()
                );
            }
        }
        eprintln!("{}: {} game lemmas", stage.name, steps.len());
    }
    Ok(())
}
