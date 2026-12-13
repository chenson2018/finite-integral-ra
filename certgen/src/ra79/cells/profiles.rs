//! Turn connected profile exclusions into a dependency-ordered Lean proof.
use super::*;
use learn::{demands, learn, Rule};

type Hints<'a> = dyn FnMut(&str, &str, &[Vec<i32>]) -> Result<Clauses> + 'a;
const NAMESPACE: &str = "RACatalog.S0N2.RA79.PairSamples.CrossingGraph.ProfileTable";
struct Test<'a> {
    t: &'a Layout,
    f: Formula,
}
fn who(b: i32) -> &'static str {
    if b == 2 {
        "Hi"
    } else {
        "Lo"
    }
}
impl<'a> Test<'a> {
    fn new(t: &'a Layout) -> Self {
        Self {
            t,
            f: Formula::default(),
        }
    }
    fn x(&self, p: char, i: usize, d: i32) -> i32 {
        lit(self.t.side.len(), "pqrsvw".find(p).unwrap(), i, d)
    }
    fn local(&mut self, p: char) {
        let t = self.t;
        let x = |i, d| lit(t.side.len(), "pqrsvw".find(p).unwrap(), i, d);
        for (i, &s) in t.side.iter().enumerate() {
            self.f
                .add([x(i, 1), x(i, -1), x(i, s)], format!("present a{p} {i}"));
        }
        for s in [2, -2] {
            for d in R {
                let row = (0..t.side.len())
                    .filter(|&i| t.side[i] == s)
                    .map(|i| x(i, d))
                    .collect::<Vec<_>>();
                self.f
                    .add(row, format!("cover{} a{p} {} (by decide)", who(s), code(d)));
            }
        }
        for &(i, j) in &t.edges {
            for d in R {
                self.f.add(
                    [-x(i, d), -x(j, d)],
                    format!("sameSign a{p} {i} {j} {} (by decide) (by decide)", code(d)),
                );
                if t.fixed.get(&(i, j)).is_some_and(|&v| v != d) {
                    self.f.add(
                        [-x(i, d), -x(j, -d)],
                        format!(
                            "wrongSign a{p} {i} {j} {} {} {}{}",
                            code(d),
                            code(-d),
                            code(-d),
                            " (by decide)".repeat(5)
                        ),
                    );
                }
            }
            let neighbours = t.comp[i].union(&t.comp[j]);
            for &u in neighbours.clone() {
                for &v in neighbours.clone() {
                    self.f.add(
                        [-x(i, t.side[i]), -x(j, t.side[j]), -x(u, 1), -x(v, -1)],
                        format!("blocked a{p} {i} {j} {u} {v} (by decide) (by decide) (by decide)"),
                    );
                }
            }
        }
    }
    fn generic(&mut self, p: char, i: usize) {
        let t = self.t;
        for (j, &s) in t.side.iter().enumerate() {
            let y = self.x(p, j, s);
            if t.comp[i].contains(&j) || (t.side[i] != s && !t.adj[i].contains(&j)) {
                for d in R {
                    self.f.add(
                        [-self.x(p, j, d)],
                        format!("g{p}.missing {j} (by decide) {} (by decide)", code(d)),
                    );
                }
            }
            if t.comp[i].contains(&j) {
                self.f
                    .add([y], format!("unit (g{p}.comparable {j} (by decide))"));
            }
            if t.side[i] == s {
                continue;
            }
            if t.adj[i].contains(&j) {
                self.f
                    .add([-y], format!("adjacent g{p} {j} (by decide) (by decide)"));
            } else {
                self.f
                    .add([y], format!("absent g{p} {j} (by decide) (by decide)"));
            }
            if let Some(&d) = t.fixed.get(&(i, j)) {
                self.f.add(
                    [-self.x(p, j, -d)],
                    format!(
                        "wrong g{p} {j} {} {} (by decide) (by decide)",
                        code(d),
                        code(-d)
                    ),
                );
            }
        }
    }
    fn edge(&mut self, out: &mut String, p: char, q: char, d: i32) {
        if !R.contains(&d) {
            return;
        }
        for (u, v, a) in [(p, q, d), (q, p, -d)] {
            let edge = if u == p {
                format!("e{p}{q}")
            } else {
                format!("(h.reverse _ _ _ e{p}{q})")
            };
            *out += &format!("  have m{u}{v} := h.matching _ _ _ {edge}\n");
            for (i, &b) in self.t.side.iter().enumerate() {
                let proof = format!("a{v} {} (by decide) m{u}{v} {i}", code(a));
                self.f
                    .add([-self.x(u, i, a), self.x(v, i, b)], format!("need {proof}"));
                self.f.add(
                    [-self.x(u, i, -a), self.x(v, i, b), self.x(v, i, a)],
                    format!("either {proof}"),
                );
            }
        }
    }
    fn prior(&mut self, p: char, earlier: &[Rule]) {
        for (i, (cube, _)) in earlier.iter().enumerate() {
            let row = cube
                .iter()
                .map(|&(j, d, v)| if v { -self.x(p, j, d) } else { self.x(p, j, d) })
                .collect::<Vec<_>>();
            self.f.add(row, format!("deny{i} h {p} l{p}"));
        }
    }
    fn close(
        self,
        tag: &str,
        key: &str,
        hints: &mut Hints<'_>,
    ) -> Result<(String, BTreeSet<usize>)> {
        let (roots, terms) = self.f.finish();
        let (used, lines) = trim(&roots, &hints(tag, key, &roots)?)?;
        let terms: Vec<_> = used.iter().map(|&i| terms[i].as_str()).collect();
        let deps = terms
            .iter()
            .filter_map(|s| {
                s.strip_prefix("deny")?
                    .split_whitespace()
                    .next()?
                    .parse()
                    .ok()
            })
            .collect();
        Ok((close(&terms, &lines), deps))
    }
}

fn cover(t: &Layout, table: &str, b: i32) -> String {
    let n = t.side.len();
    let tags = (0..n).filter(|&i| t.side[i] == b);
    let args: String = tags.clone().map(|i| format!("d ∉ p {i} → ")).collect();
    let names = tags.map(|i| format!("n{i}")).collect::<Vec<_>>().join(" ");
    let mut out = format!(
        "private theorem cover{} {{p : Profile (Fin {n})}} (a : Allowed {table} p)
    (d : Label) (r : red d) :
    {args}False := by
  intro {names}
  obtain ⟨i,t,h⟩ := a.cover d r {} (by decide)
  fin_cases i\n",
        who(b),
        code(b)
    );
    for i in 0..n {
        if t.side[i] == b {
            out += &format!("  · exact n{i} h\n");
        } else {
            out += "  · contradiction\n";
        }
    }
    out + "\n"
}

// Keep only witness branches used in the refutation.
fn prune(out: &str, proof: &str) -> String {
    let words = |s: &str| {
        s.split(|c: char| !c.is_alphanumeric() && c != '_')
            .map(str::to_owned)
            .collect::<BTreeSet<_>>()
    };
    let mut used = words(proof);
    let mut lines = vec![];
    for line in out.lines().rev() {
        if let Some(rest) = line.strip_prefix("  have ") {
            if !used.contains(rest.split_whitespace().next().unwrap()) {
                continue;
            }
        } else if let Some(rest) = line.strip_prefix("  obtain ⟨") {
            if !rest
                .split('⟩')
                .next()
                .unwrap()
                .split(',')
                .any(|s| used.contains(s))
            {
                continue;
            }
        }
        lines.push(line);
        used.extend(words(line));
    }
    lines.reverse();
    lines.join("\n") + "\n" + proof
}

fn proof(
    t: &Layout,
    table: &str,
    tag: &str,
    index: usize,
    rules: &[Rule],
    hints: &mut Hints<'_>,
) -> Result<(String, BTreeSet<usize>)> {
    let (cube, extra) = &rules[index];
    let (j, d, _) = cube[0];
    let args: String = cube
        .iter()
        .map(|&(i, c, v)| format!("{} {} p {i} → ", code(c), if v { "∈" } else { "∉" }))
        .collect();
    let intro = (0..cube.len())
        .map(|a| format!("t{a}"))
        .collect::<Vec<_>>()
        .join(" ");
    let mut out=format!("private theorem deny{index} {{live link}} (h : Realized {table} live link) (p) (lp : p ∈ live) :
    {args}False := by
  intro {intro}
  have ap := h.allowed p lp
  obtain ⟨q,gq,epq⟩ := h.targets p lp {j} _ t0
  have lq := (h.ends _ _ _ epq).2
  have aq := h.allowed q lq\n");
    let mut test = Test::new(t);
    for p in ['p', 'q'] {
        test.local(p);
        test.prior(p, &rules[..index]);
    }
    test.generic('q', j);
    for (a, &(i, c, v)) in cube.iter().enumerate() {
        let x = test.x('p', i, c);
        test.f.add(
            [if v { x } else { -x }],
            format!("{}t{a}", if v { "unit " } else { "" }),
        );
    }
    test.edge(&mut out, 'p', 'q', d);
    if *extra {
        for (w, (a, b)) in "rsvw".chars().zip(demands(d)) {
            out += &format!(
                "  obtain ⟨{w},ep{w},eq{w}⟩ := h.demands _ _ _ epq {} {} (by decide)
  have l{w} := (h.ends _ _ _ ep{w}).2
  have a{w} := h.allowed {w} l{w}\n",
                code(a),
                code(b)
            );
            test.local(w);
            test.prior(w, &rules[..index]);
            test.edge(&mut out, 'p', w, a);
            test.edge(&mut out, 'q', w, b);
        }
    }
    let (text, deps) = test.close(tag, &index.to_string(), hints)?;
    Ok((prune(&out, &text), deps))
}

fn generate(n: usize, leaf: bool, sign: i32, hints: &mut Hints<'_>) -> Result<(String, String)> {
    let t = Layout::tree(n, leaf, sign);
    let table = format!("(short {n} {leaf} {})", sign == 1);
    let tag = format!(
        "{n}{}{}",
        if leaf { "X" } else { "" },
        if sign == -1 { "R" } else { "" }
    );
    let (i, rules) = learn(&t)?;
    let mut root = Test::new(&t);
    root.local('p');
    root.generic('p', i);
    root.prior('p', &rules);
    let (text, mut pending) = root.close(&tag, "final", hints)?;
    let mut terms = BTreeMap::new();
    while let Some(j) = pending.pop_last() {
        let (term, deps) = proof(&t, &table, &tag, j, &rules, hints)?;
        terms.insert(j, term);
        pending.extend(deps);
    }
    let mut body = String::new();
    for term in terms.values() {
        writeln!(body, "{term}")?;
    }
    body += &format!(
        "theorem fail{tag} : ¬ {table}.possible := by
  rintro ⟨live,link,h⟩
  obtain ⟨p,lp,gp⟩ := h.generic {i}
  have ap := h.allowed p lp
{text}
end {NAMESPACE}\n"
    );
    let mut out = format!(
        "/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathProfileClauses
meta import Solution.Theory.RA79.ClauseProof

/-!
# Connected path profile test {tag}

Generated by `certgen ra79`.
The intermediate exclusions apply to every ordinary profile.
-/

@[expose] public section
namespace {NAMESPACE}
open Checks

set_option linter.style.longLine false\n\n"
    );
    for s in [2, -2] {
        if body.contains(&format!("cover{}", who(s))) {
            out += &cover(&t, &table, s);
        }
    }
    Ok((format!("PathShort{tag}"), out + &body))
}

fn cases(hints: &mut Hints<'_>) -> Result<Modules> {
    let mut out = vec![];
    for n in 5..=8 {
        for (leaf, sign) in [(false, 1), (false, -1), (true, 1), (true, -1)] {
            out.push(generate(n, leaf, sign, hints)?);
            if n <= 6 {
                break;
            }
        }
    }
    Ok(out)
}

type Cache = BTreeMap<String, BTreeMap<String, Clauses>>;

pub(crate) fn short_profiles() -> Result<Cache> {
    let mut cache = Cache::new();
    cases(&mut |tag, key, roots| {
        let (_, hints) = crate::ra79::solver::solve(roots)?;
        cache
            .entry(tag.to_owned())
            .or_default()
            .insert(key.to_owned(), hints.clone());
        Ok(hints)
    })?;
    Ok(cache)
}
pub(crate) fn emit(mut data: Cache) -> Result<Modules> {
    cases(&mut |tag, key, _| {
        data.get_mut(tag)
            .and_then(|m| m.remove(key))
            .with_context(|| format!("missing profile {tag}/{key}"))
    })
}
