//! SAT proofs over incidence patterns between equivalence classes.
use crate::ra79::close;
use anyhow::{ensure, Context, Result};
use std::{fs, path::Path};

mod many;
mod three;

pub fn run(args: &[String]) -> Result<()> {
    const USAGE: &str = "usage: certgen blocks <repo-root> [--write]";
    let (root, opts) = args.split_first().context(USAGE)?;
    let dir = Path::new(root).join("Solution/Theory/Blocks");
    ensure!(dir.join("Frame.lean").is_file(), "expected repository root");
    let write = match opts {
        [] => false,
        [s] if s == "--write" => true,
        _ => anyhow::bail!(USAGE),
    };
    for (name, source) in [
        ("Many", many::generate()?),
        ("TransposeSteps", many::transpose::generate()?),
        ("ThreeSteps", three::generate()?),
    ] {
        let path = dir.join(format!("{name}.lean"));
        if write {
            fs::write(&path, source)?;
        } else {
            ensure!(
                fs::read_to_string(&path)? == source,
                "{} differs",
                path.display()
            );
        }
    }
    Ok(())
}
