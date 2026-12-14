//! Generate and check the SAT-based parts of the 79₈₃ nonrepresentation proof.
mod cells;
mod constraints;
mod lean;
mod rup;
mod solver;

use anyhow::{ensure, Context, Result};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

const CASES: &[(&str, &str)] = &[
    ("short_cell", "54 53 62 52 6 5"),
    ("long_cell", "8 8R 7 7R"),
    ("paired_cell", "551 66 66R 55"),
    ("isolated", "4 5 6"),
    ("lengths", "9 11 10"),
    ("islands", "7L 8L 72 82 63"),
    ("two_trees", "75 87 77 77d 85 88 55 75d 86 76 65 55d2 661"),
    ("paths", "7 8 9 height double both spider pair fork domino"),
    ("nosquare", "leaf extension"),
    ("turns", "0 2"),
    ("incoming", "0"),
    ("six", "0"),
    ("certcycle8", "0"),
    ("double_miss", "0"),
    ("hexagon", "0"),
    ("hexextra", "0 1 2 3"),
    ("partners", "0 1"),
    ("positive", "0"),
    ("nohex", "0 1 2 3"),
    ("transfer", "marks table transfer"),
    (
        "hex_table",
        "Normal High Low PairHH PairHL PairLH PairLL Outside",
    ),
    ("directed_path11", "0"),
    ("directed_ten", "0"),
    ("isolated_three", "0"),
    ("next_direct", "0 1"),
    ("short_profiles", "0"),
    ("local", "0"),
    ("negative", "0"),
    ("forced", "0"),
    ("paired", "0"),
    ("exclude", "0"),
    ("mismatch", "0"),
    ("hit", "0"),
    ("sign", "0"),
    ("parallel_target", "0"),
    ("unpaired_sign", "0"),
    ("separated", "0 1"),
    ("partner_sign", "0 1 2"),
    ("unpaired_path", "1 -1"),
];

// Width of a probe row, and the range of rows occupied by ordinary
// witnesses. Some tests have auxiliary variables after the witnesses.
struct Rows {
    width: usize,
    start: usize,
    count: usize,
}

impl Rows {
    fn restrict(&self, roots: &mut [Vec<i32>]) -> Vec<usize> {
        let end = self.start.saturating_add(self.count);
        let rows: BTreeSet<_> = roots
            .iter()
            .flatten()
            .map(|x| (x.unsigned_abs() as usize - 1) / self.width)
            .filter(|i| (self.start..end).contains(i))
            .map(|i| i - self.start)
            .collect();
        let rows: Vec<_> = rows.into_iter().collect();
        for x in roots.iter_mut().flatten() {
            let row = (x.unsigned_abs() as usize - 1) / self.width;
            if row >= self.start {
                let removed = if row < end {
                    row - self.start - rows.binary_search(&(row - self.start)).unwrap()
                } else {
                    self.count - rows.len()
                };
                *x -= x.signum() * (removed * self.width) as i32;
            }
        }
        rows
    }
}

type Clauses = Vec<Vec<i32>>;

type Modules = Vec<(String, String)>;

#[derive(Serialize, Deserialize)]
struct Certificate {
    // Original witness indices, in the order assigned in the smaller proof.
    rows: Option<Vec<usize>>,
    roots: Clauses,
    hints: Clauses,
}

fn search(name: &str, key: &str) -> Result<Certificate> {
    let mut roots = Vec::new();
    let layout = if matches!(
        name,
        "short_cell" | "long_cell" | "paired_cell" | "isolated" | "isolated_three"
    ) {
        roots = cells::roots(name, key)?;
        None
    } else {
        let sample = constraints::build(name, key, Some(&mut |c| roots.push(c.to_vec())))?;
        let n = sample.side.len();
        // In these families the ordinary witnesses form a block of rows.
        // The double-miss test puts a sampled triple before the witnesses.
        matches!(
            name,
            "paths" | "nosquare" | "lengths" | "islands" | "two_trees" | "double_miss"
        )
        .then_some(Rows {
            width: 4 * n,
            start: n + if name == "double_miss" { 3 } else { 0 },
            count: sample.witnesses.len(),
        })
    };
    // Re-solving only the clauses used in a contradiction can substantially
    // reduce the number of Lean premises and propagation steps.
    let mut best = None;
    let mut score = usize::MAX;
    for _ in 0..8 {
        let (sel, mut hints) = solver::solve(&roots)?;
        let mut small: Clauses = sel.iter().map(|&i| std::mem::take(&mut roots[i])).collect();
        let rup::Selection {
            roots: used,
            hints: learned,
            references,
        } = rup::select(&small, &hints)?;
        let done = used.len() == roots.len();
        roots = used
            .into_iter()
            .map(|i| std::mem::take(&mut small[i]))
            .collect();
        // Count the actual propagation references, plus the binders of
        // learned clauses. Keep the weight for elaborating an initial
        // premise, which is more expensive than a local reference.
        let size =
            roots.len() * 8 + references + learned.iter().map(|&i| hints[i].len()).sum::<usize>();
        if size < score {
            let hints: Clauses = learned
                .into_iter()
                .map(|i| std::mem::take(&mut hints[i]))
                .collect();
            best = Some((roots.clone(), hints));
            score = size;
        }
        if done || hints.is_empty() {
            break;
        }
    }
    let (mut roots, mut hints) = best.context("empty search")?;
    let mut rows = None;
    if let Some(layout) = layout {
        let mut all = roots;
        let n = all.len();
        all.append(&mut hints);
        rows = Some(layout.restrict(&mut all));
        hints = all.split_off(n);
        roots = all;
    }
    Ok(Certificate { rows, roots, hints })
}

enum Inputs<'a> {
    Solve,
    Save(&'a Path),
    Read(&'a Path),
}

impl Inputs<'_> {
    fn get<T: Serialize + DeserializeOwned>(
        &self,
        name: &str,
        key: &str,
        generate: impl FnOnce() -> Result<T>,
    ) -> Result<T> {
        let file = format!("{name}-{key}.json");
        if let Self::Read(dir) = self {
            return Ok(serde_json::from_slice(&fs::read(dir.join(file))?)?);
        }
        let value = generate()?;
        if let Self::Save(dir) = self {
            use std::io::Write;
            fs::File::create_new(dir.join(file))?.write_all(&serde_json::to_vec(&value)?)?;
        }
        Ok(value)
    }

    fn generate(&self, name: &str, key: &str) -> Result<Modules> {
        if name == "short_profiles" {
            // Each table needs a family of auxiliary refutations. Their
            // dependencies determine which lemmas the emitter will visit.
            let cache = self.get(name, key, cells::short_profiles)?;
            cells::emit_profiles(cache)
        } else {
            let proof = self.get(name, key, || search(name, key))?;
            lean::emit(name, key, proof)
        }
    }

    fn all(&self) -> Result<BTreeMap<String, String>> {
        let jobs = CASES
            .iter()
            .flat_map(|&(name, keys)| keys.split_whitespace().map(move |key| (name, key)));
        let queue = std::sync::Mutex::new(jobs);
        // Large path instances have millions of clauses. Limit the number
        // of simultaneously live Varisat solvers even on many-core hosts.
        std::thread::scope(|scope| {
            let mut workers = Vec::new();
            for _ in 0..4 {
                workers.push(scope.spawn(|| -> Result<Modules> {
                    let mut modules = Vec::new();
                    loop {
                        let Some((name, key)) = queue.lock().unwrap().next() else {
                            return Ok(modules);
                        };
                        modules.extend(
                            self.generate(name, key)
                                .with_context(|| format!("RA79 {name} {key}"))?,
                        );
                        eprintln!("Generated {name} {key}");
                    }
                }));
            }
            let mut output = BTreeMap::new();
            for worker in workers {
                for (module, text) in worker.join().expect("RA79 generation worker panicked")? {
                    ensure!(!output.contains_key(&module), "duplicate module {module}");
                    output.insert(module, text);
                }
            }
            Ok(output)
        })
    }
}

// Walk the local imports to catch both omitted proofs and generators
// producing modules that no longer contribute to the catalog theorem.
fn check_modules(dir: &Path, generated: &BTreeMap<String, String>, write: bool) -> Result<()> {
    let mut todo = vec!["Nonrepresentable".to_owned()];
    let mut seen = BTreeSet::new();
    let mut changed = Vec::new();
    while let Some(name) = todo.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let path = dir.join(format!("{name}.lean"));
        let handwritten;
        let source = if let Some(text) = generated.get(&name) {
            if fs::read(&path).as_deref().ok() != Some(text.as_bytes()) {
                changed.push(name.clone());
            }
            text.as_str()
        } else {
            handwritten =
                fs::read_to_string(&path).with_context(|| format!("read {}", path.display()))?;
            ensure!(
                !handwritten.contains("closeRup [")
                    && !handwritten.contains("Generated by `certgen ra79`"),
                "no generator for {name}"
            );
            &handwritten
        };
        for line in source.lines() {
            if let Some((_, dep)) = line.split_once("import Solution.Theory.RA79.") {
                todo.push(dep.trim().to_owned());
            }
        }
    }
    for name in generated.keys() {
        ensure!(seen.contains(name), "unused generated module {name}");
    }
    ensure!(
        write || changed.is_empty(),
        "generated Lean modules differ: {}",
        changed.join(", ")
    );
    for name in changed {
        fs::write(dir.join(format!("{name}.lean")), &generated[&name])?;
    }
    Ok(())
}

pub fn run(args: &[String]) -> Result<()> {
    const USAGE: &str =
        "usage: certgen ra79 <repo-root> [--out <directory> | --from <directory>] [--write]";
    let (root, opts) = args.split_first().context(USAGE)?;
    let dir = Path::new(root).join("Solution/Theory/RA79");
    ensure!(
        dir.join("Nonrepresentable.lean").is_file(),
        "expected repository root"
    );
    let write = opts.last().is_some_and(|s| s == "--write");
    let inputs = match &opts[..opts.len() - usize::from(write)] {
        [] => Inputs::Solve,
        [op, path] if op == "--out" => {
            let dest = Path::new(path);
            fs::create_dir_all(dest)?;
            ensure!(
                dest.read_dir()?.next().is_none(),
                "output directory must be empty"
            );
            Inputs::Save(dest)
        }
        [op, path] if op == "--from" => Inputs::Read(Path::new(path)),
        _ => anyhow::bail!(USAGE),
    };
    let generated = inputs.all()?;
    check_modules(&dir, &generated, write)?;
    println!(
        "Reproduced {} Lean modules for Nonrepresentable.",
        generated.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn transfer_marks_round_trip() -> Result<()> {
        // A small complete search exercises premise selection, the optional
        // JSON interchange and generation of the final tactic invocation.
        let certificate = search("transfer", "marks")?;
        let saved = serde_json::to_vec(&certificate)?;
        let outputs = lean::emit("transfer", "marks", serde_json::from_slice(&saved)?)?;
        assert_eq!(outputs.len(), 1);
        assert_eq!(outputs[0].0, "TransferMarks");
        assert!(outputs[0].1.contains("theorem transferMarks"));
        assert!(outputs[0].1.contains("  closeRup ["));
        Ok(())
    }

    #[test]
    fn restriction_renumbers_only_witnesses_and_following_variables() {
        // Eight literals per row. Only witness rows 0 and 2 are used.
        let layout = Rows {
            width: 8,
            start: 2,
            count: 3,
        };
        let mut clauses = vec![vec![16, -17, 33, -41]];
        assert_eq!(layout.restrict(&mut clauses), [0, 2]);
        assert_eq!(clauses, [vec![16, -17, 25, -33]]);
    }
}

/// Reuse the resolution proof emitter for other catalogue entries.
pub(crate) fn close(roots: Vec<(Vec<i32>, String)>) -> Result<String> {
    let (mut clauses, mut terms): (Clauses, Vec<_>) = roots.into_iter().unzip();
    for iteration in 0..5 {
        let (sel, hints) = solver::solve(&clauses)?;
        let small: Clauses = sel.iter().map(|&i| clauses[i].clone()).collect();
        let (indices, chains) = rup::trim(&small, &hints)?;
        let used: Vec<_> = indices.into_iter().map(|i| sel[i]).collect();
        terms = used.iter().map(|&i| terms[i].clone()).collect();
        if iteration == 4 || used.len() == clauses.len() || chains.len() <= 1 {
            return Ok(lean::close(&terms, &chains));
        }
        clauses = used.iter().map(|&i| clauses[i].clone()).collect();
    }
    unreachable!()
}
