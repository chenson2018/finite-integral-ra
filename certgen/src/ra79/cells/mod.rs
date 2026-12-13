//! Ordered-label samples for paths, isolated cells and connected profile tables.
use super::lean::{bad_rule as forbidden, blue, close, label, preamble as header, red};
use super::{Certificate, Clauses, Modules};
use crate::ra79::constraints::{A, BAD, R};
use crate::ra79::rup::trim;
use anyhow::{bail, Context, Result};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;

mod joint;
mod layout;
mod learn;
mod order;
mod profiles;
mod triple;
use layout::Layout;
pub(super) use profiles::{emit as emit_profiles, short_profiles};

fn code(d: i32) -> usize {
    A.iter().position(|&a| a == d).unwrap()
}
fn lit(width: usize, p: usize, q: usize, d: i32) -> i32 {
    (1 + 4 * (p * width + q) + code(d)) as i32
}
const BASE: &str = "RACatalog.S0N2.RA79.PairSamples";
const CELL: &str = "RACatalog.S0N2.RA79.PairSamples.CrossingGraph.ShortCell";
// Root numbers follow first insertion. If several lemmas prove the same
// ordered clause, the last lemma supplies its Lean proof.
#[derive(Default)]
struct Formula {
    ids: HashMap<Vec<i32>, usize>,
    terms: Vec<String>,
    distinct: bool,
}
impl Formula {
    fn add(&mut self, row: impl Into<Vec<i32>>, term: String) {
        let row = row.into();
        if self.distinct
            && row
                .iter()
                .enumerate()
                .any(|(k, a)| row[..k].iter().any(|b| a.abs() == b.abs()))
        {
            return;
        }
        let n = self.terms.len();
        let i = *self.ids.entry(row).or_insert(n);
        if i == n {
            self.terms.push(term)
        } else {
            self.terms[i] = term
        }
    }
    fn finish(self) -> (Clauses, Vec<String>) {
        let mut roots = vec![vec![]; self.ids.len()];
        for (row, id) in self.ids {
            roots[id] = row;
        }
        (roots, self.terms)
    }
    fn domain(&mut self, width: usize, p: usize, q: usize) {
        let x = |a| lit(width, p, q, a);
        self.add(A.map(x), format!("cases4 k r M p{p} f{q}"));
        for (a, b, ne) in [
            (1, -1, "neqR r"),
            (1, 2, "rb r k"),
            (1, -2, "rb r (br k)"),
            (-1, 2, "rb (rr r) k"),
            (-1, -2, "rb (rr r) (br k)"),
            (2, -2, "neqB k"),
        ] {
            self.add(
                [-x(a), -x(b)],
                format!("Rules.unique (first M p{p} p{q}) ({ne})"),
            );
        }
    }
    fn triangles(&mut self, width: usize, p: usize, q: usize) {
        for z in 0..width {
            for (k, (a, d, t)) in BAD.into_iter().enumerate() {
                self.add(
                    [
                        -lit(width, p, q, a),
                        -lit(width, q, z, d),
                        -lit(width, p, z, t),
                    ],
                    format!("Rules.forbid {} (triangle M p{p} p{q} p{z})", forbidden(k)),
                );
            }
        }
    }
}

fn build(name: &str, key: &str) -> Result<(String, String, Formula)> {
    if name == "isolated_three" {
        return Ok(triple::build());
    }
    let layout = Layout::case(name, key)?;
    let (module, mut out) = layout.declaration(name, key);
    let f = joint::build(&layout, &mut out);
    Ok((module, out, f))
}
pub(crate) fn roots(name: &str, key: &str) -> Result<Clauses> {
    Ok(build(name, key)?.2.finish().0)
}
pub(crate) fn emit(name: &str, key: &str, data: Certificate) -> Result<Modules> {
    if name == "six" {
        return order::six(data);
    }
    let (module, mut out, f) = build(name, key)?;
    out += &f.close(data)?;
    writeln!(
        out,
        "\nend {}",
        if name == "isolated_three" { BASE } else { CELL }
    )?;
    Ok(vec![(module, out)])
}

impl Formula {
    fn close(&self, data: Certificate) -> Result<String> {
        let Certificate { roots, hints, .. } = data;
        let (used, lines) = trim(&roots, &hints)?;
        let terms: Vec<&str> = used
            .into_iter()
            .map(|i| {
                self.ids
                    .get(&roots[i])
                    .map(|&j| self.terms[j].as_str())
                    .with_context(|| format!("unknown cell clause {:?}", roots[i]))
            })
            .collect::<Result<_>>()?;
        Ok(close(&terms, &lines))
    }
}
