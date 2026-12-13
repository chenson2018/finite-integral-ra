//! Extract the part of an LRAT proof reaching the empty clause. Input clauses
//! retain their indices in the Python enumerator, even after further passes.
use anyhow::{bail, ensure, Context, Result};
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path;
use std::process::{Command, Stdio};

type Clause = Vec<i32>;

#[derive(Clone)]
pub(super) struct Core {
    pub roots: Vec<Clause>,
    pub ids: Vec<usize>,
    pub hints: Vec<Clause>,
}

fn trace(reader: impl BufRead, count: usize) -> Result<(Vec<usize>, Vec<Clause>)> {
    let mut steps = Vec::new();
    for line in reader.lines() {
        let line = line?;
        let mut tokens = line.split_whitespace();
        let id = tokens.next().context("missing LRAT id")?.parse::<usize>()?;
        if tokens.clone().next() == Some("d") {
            continue;
        }
        let mut row = tokens
            .map(str::parse::<i32>)
            .collect::<Result<Vec<_>, _>>()?;
        ensure!(row.pop() == Some(0), "unterminated LRAT step");
        let split = row
            .iter()
            .position(|&v| v == 0)
            .context("missing clause terminator")?;
        let deps = row.split_off(split + 1);
        row.pop();
        ensure!(
            deps.iter().all(|&v| v > 0 && (v as usize) < id),
            "expected a reverse unit propagation step"
        );
        steps.push((id, row, deps));
    }
    let (last, row, _) = steps.last().context("no LRAT proof")?;
    ensure!(row.is_empty(), "proof does not end in a contradiction");
    let mut live = HashSet::from([*last]);
    let mut hints = Vec::new();
    for (id, row, deps) in steps.into_iter().rev() {
        if live.remove(&id) {
            live.extend(deps.into_iter().map(|i| i as usize));
            if !row.is_empty() {
                hints.push(row);
            }
        }
    }
    hints.reverse();
    let mut ids: Vec<_> = live.into_iter().map(|i| i - 1).collect();
    ids.sort_unstable();
    ensure!(ids.iter().all(|&i| i < count), "missing LRAT antecedent");
    Ok((ids, hints))
}

fn solve(cnf: &Path, count: usize) -> Result<(Vec<usize>, Vec<Clause>)> {
    let proof = cnf.with_extension("lrat");
    let status = Command::new("cadical")
        .args(["-q", "--lrat", "--no-binary", "--plain"])
        .arg(cnf)
        .arg(&proof)
        .stdout(Stdio::null())
        .status()
        .context("run certgen under lake env to find cadical")?;
    ensure!(
        status.code() == Some(20),
        "expected UNSAT from CaDiCaL, got {status}"
    );
    trace(BufReader::new(File::open(proof)?), count)
}

fn read_clause(line: &str) -> Result<Clause> {
    let mut row = line
        .split_ascii_whitespace()
        .map(str::parse::<i32>)
        .collect::<Result<Vec<_>, _>>()?;
    ensure!(row.pop() == Some(0), "unterminated DIMACS clause");
    Ok(row)
}

impl Core {
    // The initial formula can have over ten million clauses. Read back
    // only those which the solver actually used.
    pub fn first(cnf: &Path) -> Result<Self> {
        let mut input = BufReader::new(File::open(cnf)?);
        let mut buf = String::new();
        input.read_line(&mut buf)?;
        let count = buf
            .split_whitespace()
            .nth(3)
            .context("missing DIMACS size")?
            .parse()?;
        let (ids, hints) = solve(cnf, count)?;
        let mut roots = Vec::with_capacity(ids.len());
        for i in 0..count {
            buf.clear();
            if input.read_line(&mut buf)? == 0 {
                bail!("short DIMACS file");
            }
            if ids.get(roots.len()) == Some(&i) {
                roots.push(read_clause(&buf)?);
            }
        }
        Ok(Self { roots, ids, hints })
    }

    // Some searches number a repeated clause by its last occurrence, and
    // witness restriction changes the numbering of the entire input.
    pub fn reindex(&mut self, cnf: &Path) -> Result<()> {
        let mut wanted: HashMap<_, _> = self.roots.iter().map(|c| (c.as_slice(), None)).collect();
        let mut input = BufReader::new(File::open(cnf)?);
        let mut buf = String::new();
        input.read_line(&mut buf)?;
        for i in 0.. {
            buf.clear();
            if input.read_line(&mut buf)? == 0 {
                break;
            }
            if let Some(index) = wanted.get_mut(read_clause(&buf)?.as_slice()) {
                *index = Some(i);
            }
        }
        self.ids = self
            .roots
            .iter()
            .map(|row| wanted[row.as_slice()].context("clause missing after witness restriction"))
            .collect::<Result<_>>()?;
        Ok(())
    }

    pub fn reduce(&self, cnf: &Path, seed: Option<usize>) -> Result<Self> {
        let order = match seed {
            Some(seed) => permutation(self.roots.len(), seed)?,
            None => (0..self.roots.len()).collect(),
        };
        let mut file = BufWriter::new(File::create(cnf)?);
        let bound = self
            .roots
            .iter()
            .flatten()
            .map(|x| x.abs())
            .max()
            .context("empty core")?;
        writeln!(file, "p cnf {bound} {}", order.len())?;
        for &i in &order {
            for x in &self.roots[i] {
                write!(file, "{x} ")?;
            }
            writeln!(file, "0")?;
        }
        file.flush()?;
        let (used, hints) = solve(cnf, order.len())?;
        let roots = used.iter().map(|&i| self.roots[order[i]].clone()).collect();
        let ids = used.iter().map(|&i| self.ids[order[i]]).collect();
        Ok(Self { roots, ids, hints })
    }
}

// These searches saved hints *after* checking them by propagation. The
// checker swaps literals to keep its two watched positions at the front.
// Reproduce that order since it affects the subsequent Lean proof trace.
impl Core {
    pub fn replay(&mut self, sorted: bool) -> Result<()> {
        let mut order: Vec<_> = (0..self.ids.len()).collect();
        if sorted {
            order.sort_by_key(|&i| self.ids[i]);
        }
        let mut clauses: Vec<_> = order.into_iter().map(|i| self.roots[i].clone()).collect();
        let base = clauses.len();
        clauses.append(&mut self.hints);
        let mut watches: HashMap<i32, Vec<usize>> = HashMap::new();
        let mut units: Vec<i32> = Vec::new();
        let mut known = HashSet::new();
        let mut todo = Vec::new();
        for i in 0..=clauses.len() {
            if i >= base {
                known.clear();
                todo.clone_from(&units);
                if let Some(goal) = clauses.get(i) {
                    todo.extend(goal.iter().map(|x| -x));
                }
                loop {
                    let x = todo.pop().context("failed to propagate to contradiction")?;
                    if known.contains(&-x) {
                        break;
                    }
                    if !known.insert(x) {
                        continue;
                    }
                    let mut pos = 0;
                    while let Some(&idx) = watches.get(&x).and_then(|v| v.get(pos)) {
                        let row = &mut clauses[idx];
                        if row[0] == -x {
                            row.swap(0, 1);
                        }
                        if !known.contains(&row[0]) {
                            if let Some(k) = (2..row.len()).find(|&k| !known.contains(&-row[k])) {
                                row.swap(1, k);
                                watches.entry(-row[1]).or_default().push(idx);
                                watches.get_mut(&x).unwrap().swap_remove(pos);
                                continue;
                            }
                            todo.push(row[0]);
                        }
                        pos += 1;
                    }
                }
            }
            if let Some(row) = clauses.get(i) {
                if row.len() == 1 {
                    units.push(row[0]);
                } else {
                    for &x in &row[..2] {
                        watches.entry(-x).or_default().push(i);
                    }
                }
            }
        }
        self.hints = clauses.split_off(base);
        self.ids.sort_unstable();
        Ok(())
    }
}

pub(super) fn permutation(size: usize, seed: usize) -> Result<Vec<usize>> {
    // Match the seeded permutations used in the original searches.
    let out = super::adapter("permutation")
        .arg(size.to_string())
        .arg(seed.to_string())
        .output()?;
    ensure!(out.status.success(), "failed to generate permutation");
    Ok(serde_json::from_slice(&out.stdout)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trace_follows_the_empty_clause_and_ignores_deletions() {
        let proof = b"6 1 0 1 2 0\n7 9 0 5 0\n7 d 5 7 0\n8 0 6 3 4 0\n";
        let (roots, learned) = trace(&proof[..], 5).unwrap();
        assert_eq!(roots, [0, 1, 2, 3]);
        assert_eq!(learned, [vec![1]]);
    }

    #[test]
    fn incomplete_proofs_and_non_rup_steps_fail() {
        assert!(trace(&b"3 1 0 1 2 0\n"[..], 2).is_err());
        assert!(trace(&b"3 0 -2 0\n"[..], 2).is_err());
        assert!(trace(&b"4 0 3 0\n"[..], 2).is_err());
    }
}
