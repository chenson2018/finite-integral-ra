//! Reproduce the SAT inputs of the checked nonrepresentation proof for 79₈₃.
//! The clause ordering is shared with the Lean emitters. CaDiCaL and Glucose
//! only supply search hints, which closeRup turns into kernel-checked proofs.
mod profile;
mod solver;

use anyhow::{ensure, Context, Result};
use serde_json::{json, Value};
use solver::Core;
use std::collections::BTreeSet;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

struct Case<'a> {
    src: &'a Path,
    work: &'a Path,
    name: &'a str,
    key: &'a str,
}

// Width of a probe row, and the range of rows occupied by ordinary
// witnesses. Some tests have auxiliary variables after the witnesses.
struct Rows {
    width: usize,
    start: usize,
    count: usize,
}

impl Rows {
    fn restrict(&self, proof: &mut Core) -> Vec<usize> {
        let end = self.start.saturating_add(self.count);
        let rows: BTreeSet<_> = proof
            .roots
            .iter()
            .flatten()
            .map(|x| (x.unsigned_abs() as usize - 1) / self.width)
            .filter(|i| (self.start..end).contains(i))
            .map(|i| i - self.start)
            .collect();
        let rows: Vec<_> = rows.into_iter().collect();
        for x in proof.roots.iter_mut().flatten() {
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

fn score(core: &Core) -> usize {
    // The original size comparison counts spaces after commas.
    format!("{:?}", core.hints).len() + core.ids.len()
}

fn adapter(operation: &str) -> Command {
    let mut command = Command::new("python3");
    command.args(["-B", "-c", include_str!("adapter.py"), operation]);
    command
}

impl Case<'_> {
    fn python(&self, path: &Path, operation: &str, option: &str) -> Result<Vec<u8>> {
        let out = adapter(operation)
            .arg(self.src)
            .args([self.name, self.key])
            .arg(path)
            .arg(option)
            .stderr(Stdio::inherit())
            .output()?;
        ensure!(out.status.success(), "RA79 formula adapter failed");
        Ok(out.stdout)
    }

    fn formula(&self, path: &Path, use_rows: Option<&[usize]>) -> Result<Option<Rows>> {
        let out = self.python(path, "dimacs", &serde_json::to_string(&use_rows)?)?;
        let meta: Option<(usize, Option<usize>)> = serde_json::from_slice(&out)?;
        Ok(meta.map(|(n, count)| Rows {
            width: 4 * n,
            start: n + if self.name == "double_miss" { 3 } else { 0 },
            count: count.unwrap_or(usize::MAX),
        }))
    }

    fn search(&self) -> Result<Value> {
        let output = self.work.join("glucose.json");
        match self.name {
            "long_cell" | "short_cell" | "paired_cell" => self.cells(&output),
            "incoming" | "turns" | "six" | "next_direct" | "short_profiles" => {
                let version = match self.name {
                    "next_direct" | "short_profiles" => "glucose4",
                    _ => "glucose42",
                };
                self.python(&output, "hints", version)?;
                Ok(serde_json::from_reader(fs::File::open(output)?)?)
            }
            _ => self.cadical(),
        }
    }

    // Compare the Lean proof sizes after each pass, keeping the first
    // minimum. A later pass may discard unused roots without saving lines.
    fn cells(&self, path: &Path) -> Result<Value> {
        self.python(path, "cells", "")?;
        let mut roots: Vec<Vec<i32>> = serde_json::from_slice(&fs::read(path)?)?;
        let mut ids: Vec<_> = (0..roots.len()).collect();
        let mut size = usize::MAX;
        let mut best = None;
        // The two largest profiles retain only the live learned clauses of
        // a specific pass. Case 54 then promotes all forced units and trims
        // a second time to shorten subsequent propagation chains.
        let passes = match (self.name, self.key) {
            ("short_cell", "53") => 9,
            ("short_cell", "54") => 4,
            _ => 8,
        };
        for pass in 0..passes {
            if pass > 0 {
                fs::write(path, serde_json::to_vec(&roots)?)?;
            }
            self.python(path, "solve", "glucose4")?;
            let hints = serde_json::from_slice::<Vec<Vec<i32>>>(&fs::read(path)?)?;
            let (used, learned) = profile::trim(&roots, &hints)?;
            let lines = used.len() + learned.len();
            if pass + 1 == passes && self.name == "short_cell" && matches!(self.key, "53" | "54") {
                let ids: Vec<_> = used.iter().map(|&i| ids[i]).collect();
                let hints: Vec<_> = learned.iter().map(|&i| &hints[i]).collect();
                if self.key == "53" {
                    return Ok(json!([ids, hints]));
                }
                let roots: Vec<_> = used
                    .iter()
                    .map(|&i| std::mem::take(&mut roots[i]))
                    .collect();
                fs::write(path, serde_json::to_vec(&roots)?)?;
                self.python(path, "units", "")?;
                let mut prefix: Vec<Vec<i32>> = serde_json::from_slice(&fs::read(path)?)?;
                prefix.extend(hints.into_iter().cloned());
                let (used, learned) = profile::trim(&roots, &prefix)?;
                let ids: Vec<_> = used.iter().map(|&i| ids[i]).collect();
                let hints: Vec<_> = learned.iter().map(|&i| &prefix[i]).collect();
                return Ok(json!([ids, hints]));
            }
            if hints.is_empty() {
                let ids: Vec<_> = used.iter().map(|&i| ids[i]).collect();
                return Ok(json!([ids, hints]));
            }
            if lines < size {
                best = Some(json!([ids, hints]));
                size = lines;
            }
            if used.len() == ids.len() {
                break;
            }
            ids = used.iter().map(|&i| ids[i]).collect();
            roots = used
                .iter()
                .map(|&i| std::mem::take(&mut roots[i]))
                .collect();
        }
        best.context("missing profile proof")
    }

    fn cadical(&self) -> Result<Value> {
        let cnf = self.work.join("full.cnf");
        let small = self.work.join("core.cnf");
        let layout = self.formula(&cnf, None)?;
        let mut core = Core::first(&cnf)?;
        let mut witnesses = None;
        match self.name {
            "double_miss" | "nosquare" => {
                for seed in 0..5 {
                    core = core.reduce(&small, Some(seed))?;
                }
                let use_rows = layout
                    .context("missing witness layout")?
                    .restrict(&mut core);
                self.formula(&cnf, Some(&use_rows))?;
                core = Core::first(&cnf)?;
                core.reindex(&cnf)?;
                for seed in 0..5 {
                    core = core.reduce(&small, Some(seed))?;
                }
                core.replay(false)?;
                witnesses = Some(use_rows);
            }
            "paths" | "lengths" | "islands" => {
                let passes = if self.name == "islands" || self.key == "10" {
                    4
                } else {
                    5
                };
                for _ in 0..passes {
                    core = core.reduce(&small, None)?;
                }
                let use_rows = layout
                    .context("missing witness layout")?
                    .restrict(&mut core);
                self.formula(&cnf, Some(&use_rows))?;
                core.reindex(&cnf)?;
                core = core.reduce(&small, None)?;
                let mut best = core.clone();
                // The initial candidate was saved in the first permutation's
                // order even when none of the four passes improved its score.
                let initial = solver::permutation(best.ids.len(), 0)?;
                best.ids = initial.iter().map(|&i| best.ids[i]).collect();
                for seed in 0..4 {
                    core = core.reduce(&small, Some(seed))?;
                    if score(&core) < score(&best) {
                        best = core.clone();
                    }
                }
                core = best;
                witnesses = Some(use_rows);
            }
            "two_trees" => {
                for seed in 0..4 {
                    core = core.reduce(&small, Some(seed))?;
                }
                let use_rows = layout
                    .context("missing witness layout")?
                    .restrict(&mut core);
                for seed in 7..11 {
                    core = core.reduce(&small, Some(seed))?;
                }
                self.formula(&cnf, Some(&use_rows))?;
                core.reindex(&cnf)?;
                core.replay(true)?;
                witnesses = Some(use_rows);
            }
            "certcycle8" => {
                core.reindex(&cnf)?;
                for seed in 0..2 {
                    let next = core.reduce(&small, Some(seed))?;
                    if score(&next) < score(&core) {
                        core = next;
                    }
                }
                core.ids.sort_unstable();
            }
            "positive" => {
                core.reindex(&cnf)?;
                for seed in 0..8 {
                    core = core.reduce(&small, Some(seed))?;
                }
                core.replay(true)?;
            }
            "isolated" => {
                let mut best = core.clone();
                for _ in 1..8 {
                    core = core.reduce(&small, None)?;
                    if core.ids.len() + core.hints.len() < best.ids.len() + best.hints.len() {
                        best = core.clone();
                    }
                }
                core = best;
            }
            _ => {
                let passes = match self.name {
                    "directed_path11" | "transfer" => 6,
                    "directed_ten" => 2,
                    "isolated_three" => 5,
                    "partners" | "nohex" | "hexextra" | "hexagon" | "hex_table" => 3,
                    _ => anyhow::bail!("unknown SAT test"),
                };
                for _ in 1..passes {
                    core = core.reduce(&small, None)?;
                }
                if self.name == "transfer" {
                    core.reindex(&cnf)?;
                }
            }
        }
        Ok(match witnesses {
            Some(rows) => json!([rows, core.ids, core.hints]),
            None => json!([core.ids, core.hints]),
        })
    }
}

enum Shape {
    Single,
    List,
    Map,
    PerCase,
}

// The order within List is part of the interface to the Lean emitters.
// PerCase uses one file per test. The other shapes bundle several tests.
fn batches() -> Vec<(&'static str, Shape, &'static str)> {
    use Shape::*;
    vec![
        ("lean/short_cell", PerCase, "54 53 62 52 6 5"),
        ("lean/long_cell", PerCase, "8 8R 7 7R"),
        ("lean/paired_cell", PerCase, "551 66 66R 55"),
        ("lean/isolated", PerCase, "4 5 6"),
        ("parallel/lengths", Map, "9 11 10"),
        ("parallel/islands", Map, "7L 8L 72 82 63"),
        (
            "rectangle/two_trees",
            Map,
            "75 87 77 77d 85 88 55 75d 86 76 65 55d2 661",
        ),
        (
            "parallel/paths",
            Map,
            "7 8 9 height double both spider pair fork domino",
        ),
        ("parallel/nosquare", List, "leaf extension"),
        ("parallel/turns", List, "0 2"),
        ("parallel/incoming", Single, "0"),
        ("parallel/six", Single, "0"),
        ("parallel/cycles/certcycle8", Single, "0"),
        ("rectangle/double_miss", Single, "0"),
        ("rectangle/hexagon", Single, "0"),
        ("rectangle/hexextra", List, "0 1 2 3"),
        ("rectangle/hidden/partners", List, "0 1"),
        ("rectangle/hidden/positive", Single, "0"),
        ("rectangle/nohex", List, "0 1 2 3"),
        ("rectangle/transfer", Map, "marks table transfer"),
        (
            "lean/hex_table",
            Map,
            "Normal High Low PairHH PairHL PairLH PairLL Outside",
        ),
        ("lean/directed_path11", Single, "0"),
        ("lean/directed_ten", Single, "0"),
        ("lean/isolated_three", Single, "0"),
        ("lean/next_direct", List, "0 1"),
        ("lean/short_profiles", Single, "0"),
    ]
}

fn save(dir: &Path, stem: &str, value: &Value) -> Result<()> {
    let path = dir.join(format!("{stem}.json.gz"));
    fs::create_dir_all(path.parent().unwrap())?;
    let file = fs::File::create_new(path)?;
    let mut child = adapter("archive")
        .arg(stem)
        .stdin(Stdio::piped())
        .stdout(file)
        .spawn()?;
    let write = child
        .stdin
        .take()
        .unwrap()
        .write_all(&serde_json::to_vec(value)?);
    let status = child.wait()?;
    write?;
    ensure!(status.success(), "gzip failed for {stem}");
    Ok(())
}

fn generate(src: &Path, work: &Path, out: &Path) -> Result<()> {
    let batches = batches();
    let jobs: Vec<_> = batches
        .iter()
        .flat_map(|(path, _, keys)| {
            let name = path.rsplit('/').next().unwrap();
            keys.split_whitespace().map(move |key| (name, key))
        })
        .collect();
    // Each worker reuses its scratch directory. Even the largest initial
    // formula is streamed to disk, and the next test replaces it.
    let next = std::sync::Mutex::new(jobs.iter());
    std::thread::scope(|scope| -> Result<()> {
        let mut workers = Vec::new();
        for i in 0..4 {
            let dir = work.join(i.to_string());
            fs::create_dir(&dir)?;
            let next = &next;
            workers.push(scope.spawn(move || -> Result<()> {
                loop {
                    let Some(&(name, key)) = next.lock().unwrap().next() else {
                        return Ok(());
                    };
                    let case = Case {
                        src,
                        work: &dir,
                        name,
                        key,
                    };
                    let proof = case
                        .search()
                        .with_context(|| format!("{name} {key}"))
                        .inspect_err(|_| {
                            // Stop scheduling more SAT calls after a failure.
                            *next.lock().unwrap() = [].iter();
                        })?;
                    fs::write(
                        work.join(format!("{name}-{key}")),
                        serde_json::to_vec(&proof)?,
                    )?;
                    eprintln!("Solved {name} {key}");
                }
            }));
        }
        for thread in workers {
            thread.join().unwrap()?;
        }
        Ok(())
    })?;
    for (path, shape, keys) in batches {
        let name = path.rsplit('/').next().unwrap();
        let mut group = match shape {
            Shape::Map => json!({}),
            Shape::List => json!([]),
            _ => Value::Null,
        };
        for key in keys.split_whitespace() {
            let proof: Value =
                serde_json::from_slice(&fs::read(work.join(format!("{name}-{key}")))?)?;
            match shape {
                Shape::Single => group = proof,
                Shape::Map => group[key] = proof,
                Shape::List => group.as_array_mut().unwrap().push(proof),
                Shape::PerCase => {
                    let sep = if name == "isolated" { "_" } else { "" };
                    save(out, &format!("{path}{sep}{key}"), &proof)?;
                }
            }
        }
        if !matches!(shape, Shape::PerCase) {
            save(out, path, &group)?;
        }
    }
    Ok(())
}

struct TempDir(PathBuf);
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn run(args: &[String]) -> Result<()> {
    ensure!(
        args.len() == 1 || (args.len() == 3 && args[1] == "--out"),
        "usage: certgen ra79 <repo-root> [--out <directory>]"
    );
    let src = Path::new(&args[0])
        .join("Solution/Theory/RA79/high_triangles")
        .canonicalize()?;
    let tmp = std::env::temp_dir().join(format!("certgen-ra79-{}", std::process::id()));
    fs::create_dir(&tmp)?;
    let temp = TempDir(tmp);
    let out = if let Some(dest) = args.get(2) {
        let dest = PathBuf::from(dest);
        ensure!(
            !dest.exists() || dest.read_dir()?.next().is_none(),
            "output directory must be empty"
        );
        dest
    } else {
        temp.0.join("inputs")
    };
    let version = Command::new("cadical")
        .arg("--version")
        .output()
        .context("run under lake env to find cadical")?;
    ensure!(
        version.status.success() && String::from_utf8_lossy(&version.stdout).trim() == "3.0.1",
        "use CaDiCaL 3.0.1 from the Lean toolchain"
    );
    let python = Command::new("python3")
        .args(["-c", "import pysat; print(pysat.__version__)"])
        .output()?;
    ensure!(
        python.status.success() && python.stdout == b"1.9.dev27\n",
        "run with python-sat==1.9.dev27 (see the RA79 proof guide)"
    );
    generate(&src, &temp.0, &out)?;
    if args.len() == 1 {
        ensure!(
            Command::new("python3")
                .arg("-B")
                .arg(src.join("lean/check_generated.py"))
                .arg(&out)
                .status()?
                .success(),
            "generated Lean files did not match"
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn restriction_renumbers_only_witnesses_and_following_variables() {
        // Eight literals per row. Keep witness rows 0 and 2, followed by
        // an auxiliary variable, removing the intervening eight slots.
        let layout = Rows {
            width: 8,
            start: 2,
            count: 3,
        };
        let mut core = Core {
            roots: vec![vec![16, -17, 33, -41]],
            ids: vec![0],
            hints: vec![],
        };
        assert_eq!(layout.restrict(&mut core), [0, 2]);
        assert_eq!(core.roots, [vec![16, -17, 25, -33]]);
    }
}
