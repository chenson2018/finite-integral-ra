use super::*;
pub(super) type Demand = (usize, usize, i32, i32);

// Two columns and the respective labels from them to the requested witness.
fn requests(key: &str) -> Result<Vec<Demand>> {
    Ok(match key {
        "5" => vec![(2, 3, -1, -2)],
        "6" => vec![
            (0, 3, 1, -1),
            (0, 5, -1, 1),
            (1, 6, -1, 1),
            (2, 5, 1, -1),
            (2, 7, -1, 1),
            (3, 6, 1, -1),
            (4, 7, 1, -1),
        ],
        "52" => vec![
            (1, 9, 1, 1),
            (1, 10, 1, -1),
            (1, 10, -1, -1),
            (2, 10, 1, 1),
            (2, 11, -1, 1),
            (2, 11, -1, -1),
            (3, 11, 1, -1),
            (3, 11, -1, 1),
            (5, 13, 1, 1),
            (5, 13, -1, -1),
        ],
        "53" => vec![
            (0, 11, 1, 1),
            (1, 11, 1, -1),
            (1, 11, -1, 1),
            (1, 11, -1, -1),
            (2, 12, 1, 1),
            (2, 12, -1, -1),
            (2, 13, 1, 1),
            (2, 13, -1, 1),
            (3, 13, 1, -1),
            (3, 13, -1, -1),
            (4, 14, 1, -1),
        ],
        "54" => vec![
            (0, 13, 1, 1),
            (0, 13, -1, 1),
            (1, 13, 1, -1),
            (1, 13, -1, 1),
            (1, 14, -1, -1),
            (2, 14, -1, -1),
            (2, 15, -1, 1),
            (2, 15, -1, -1),
        ],
        "62" => vec![
            (1, 10, 1, -1),
            (2, 11, -1, 1),
            (2, 12, -1, 1),
            (3, 12, 1, 1),
            (0, 3, 1, -1),
            (0, 3, -1, -1),
            (1, 6, -1, 1),
            (1, 6, -1, -1),
            (1, 8, -1, 1),
            (1, 8, -1, -1),
            (2, 5, 1, 1),
        ],
        "7" => vec![
            (0, 3, 1, -1),
            (0, 5, 1, 1),
            (0, 5, -1, 1),
            (3, 11, 1, -1),
            (3, 11, -1, 1),
        ],
        "7R" => vec![],
        "8" => vec![(0, 3, 1, -1), (1, 6, -1, 1), (2, 5, 1, -1), (4, 7, 1, -1)],
        "8R" => vec![],
        "55" => vec![(4, 9, -1, -1)],
        "551" => vec![
            (5, 10, 1, 1),
            (7, 10, 1, 1),
            (0, 11, -1, -1),
            (1, 8, -1, 1),
            (4, 9, -1, -1),
            (7, 10, -1, -1),
        ],
        "66" => vec![(3, 8, 1, -1), (2, 5, 1, 1), (8, 11, 1, 1)],
        "66R" => vec![(4, 9, 1, -1), (3, 10, 1, -1)],
        _ => bail!("unknown path case {key}"),
    })
}

type Edge = (usize, usize);

#[derive(Default)]
pub(super) struct Layout {
    pub side: Vec<i32>,
    pub edges: Vec<Edge>,
    pub fixed: BTreeMap<Edge, i32>,
    pub adj: Vec<BTreeSet<usize>>,
    pub comp: Vec<BTreeSet<usize>>,
    pub tips: Vec<Edge>,
    pub pins: Vec<(usize, usize, usize, usize)>,
    pub demands: Vec<Demand>,
    pub isolated: bool,
    pub paired: bool,
    n: usize,
    extra: usize,
}

impl Layout {
    fn complete(&mut self) {
        self.adj = vec![BTreeSet::new(); self.side.len()];
        for &(i, j) in &self.edges {
            self.adj[i].insert(j);
            self.adj[j].insert(i);
        }
        self.comp = self
            .adj
            .iter()
            .map(|s| {
                self.adj
                    .iter()
                    .enumerate()
                    .filter_map(|(j, t)| (s.is_subset(t) || t.is_subset(s)).then_some(j))
                    .collect()
            })
            .collect();
        for ((i, j), d) in self.fixed.clone() {
            self.fixed.insert((j, i), -d);
        }
    }
    pub fn marker(&self, i: usize, j: usize) -> usize {
        self.side.len()
            + self
                .edges
                .iter()
                .position(|&e| e == (i.min(j), i.max(j)))
                .unwrap()
    }
    pub fn tree(n: usize, leaf: bool, sign: i32) -> Self {
        // Normalize the first two internal steps. The middle step on eight
        // vertices has no prescribed sign.
        let mut t = Self {
            n,
            side: (0..n).map(|i| if i % 2 == 0 { 2 } else { -2 }).collect(),
            edges: (0..n - 1).map(|i| (i, i + 1)).collect(),
            fixed: BTreeMap::from([
                ((1, 2), 1),
                ((2, 3), 1),
                ((n - 4, n - 3), sign),
                ((n - 3, n - 2), sign),
            ]),
            ..Self::default()
        };
        if leaf {
            t.side.push(2);
            t.edges.push((3, n));
        }
        t.complete();
        t
    }

    pub fn case(name: &str, key: &str) -> Result<Self> {
        let n = key
            .get(..1)
            .context("missing path size")?
            .parse::<usize>()?;
        let sign = if key.ends_with('R') { -1 } else { 1 };
        let mut t = match name {
            "isolated" => Self {
                n,
                extra: n,
                isolated: true,
                ..Self::default()
            },
            "paired_cell" => {
                let mut t = Self {
                    n,
                    extra: usize::from(key == "551"),
                    paired: true,
                    side: [2, -2].repeat(n),
                    ..Self::default()
                };
                for (p, d) in [(0, 1), (n, sign)] {
                    t.edges.extend((p..p + n - 1).map(|i| (i, i + 1)));
                    t.fixed.extend((p + 1..p + n - 2).map(|i| ((i, i + 1), d)));
                }
                t
            }
            "long_cell" | "short_cell" => {
                let mut t = Self::tree(n, false, sign);
                t.extra = if key.len() == 2 && sign == 1 {
                    key[1..].parse()?
                } else {
                    1
                };
                t
            }
            _ => bail!("unknown layout {name}"),
        };
        if !t.isolated {
            t.demands = requests(key)?;
            let paths = if t.paired { vec![0, n] } else { vec![0] };
            for &p in &paths {
                t.pins.push((p, p + 1, p + 2, p + 3));
            }
            for p in paths {
                let q = p + n - 1;
                t.pins.push((q, q - 1, q - 2, q - 3));
            }
            t.tips.extend(t.pins.iter().map(|&(i, j, _, _)| (i, j)));
            if key == "5" {
                t.pins.clear();
            }
        }
        for _ in 0..t.extra {
            let i = t.side.len();
            t.side.extend([2, -2]);
            t.edges.push((i, i + 1));
            t.tips.push((i, i + 1));
        }
        t.complete();
        if t.isolated {
            t.isolated_demands();
        }
        Ok(t)
    }

    fn isolated_demands(&mut self) {
        let (n, m) = (self.n, self.side.len());
        let w = &mut self.demands;
        for (i, &(u, v)) in self.edges.iter().enumerate() {
            for p in [u, v] {
                for a in R {
                    for b in R {
                        w.push((p, m + i, a, b));
                    }
                }
            }
        }
        for p in 0..m {
            for q in p + 1..m {
                if self.side[p] != self.side[q] && p / 2 != q / 2 {
                    for a in R {
                        for b in R {
                            w.push((p, q, a, b));
                        }
                    }
                }
            }
        }
        if n == 4 {
            for i in 0..n {
                for d in R {
                    for j in 0..n {
                        if j != i {
                            w.push((2 * i, 2 * j + 1, d, -2));
                        }
                    }
                    for j in 0..n {
                        w.push((2 * i, 2 * j + 1, 2, d));
                    }
                }
            }
            // Compare each separator witness with every representative
            // on the same side as the endpoint used for the witness.
            for k in 0..8 * n {
                let endpoint = w[k].0;
                for y in 0..m {
                    if self.side[y] == self.side[endpoint] {
                        for d in R {
                            w.push((3 * n + k, y, d, self.side[y]));
                        }
                    }
                }
            }
        } else {
            for q in (3..m).step_by(2) {
                for d in R {
                    w.push((0, q, d, -2));
                }
            }
        }
    }

    pub fn declaration(&self, name: &str, key: &str) -> (String, String) {
        let (n, m, extra) = (self.n, self.side.len(), self.extra);
        if self.isolated {
            let last = if n == 4 {
                "IsolatedMixed"
            } else {
                "IsolatedThreeRules"
            };
            let rules = format!("IsolatedOrder\npublic import Solution.Theory.RA79.ShortCellRules\npublic import Solution.Theory.RA79.{last}");
            let mut out = header(
                &rules,
                &format!("Excluding {n} isolated cells"),
                CELL,
                " ParallelSix",
            );
            out += &format!(
                "theorem isolated{n} {{X : Type*}} [Nonempty X] {{M : code.Rep X}} {{b : ℕ}}
    (t : Blue b) (s : ∀ c : Part M b, Single c) (T : Fin {n} ≃ Cell M b) : False := by
  let d := 1
  have r : Red d := .inl rfl
  obtain ⟨V,E,a,all,h,l,apart,sorted,oh,ol⟩ := Cell.order (n := {}) t s T\n",
                n - 1
            );
            return (format!("Isolated{n}"), out);
        }
        let (module, rules, title, lemma, layout) = if self.paired {
            (
                "PathPair",
                "PathPairLayout",
                format!("Two paths, case {key}"),
                "pair",
                format!("PairLayout {n} V b"),
            )
        } else {
            let (module, title) = if name == "long_cell" {
                (
                    "LongCell",
                    format!("A path with one isolated edge, case {key}"),
                )
            } else {
                let descriptor = if extra == 1 {
                    "one isolated edge".to_string()
                } else {
                    format!("{extra} isolated edges")
                };
                (
                    "ShortCell",
                    format!("A path on {n} vertices and {descriptor}"),
                )
            };
            (
                module,
                "ShortCellRules",
                title,
                "fail",
                format!("PathWithCells {n} false {extra} V b) (all : Function.Surjective V"),
            )
        };
        let mut out = header(rules, &title, CELL, "");
        out += &format!(
            "theorem {lemma}{key} {{X : Type*}} [Nonempty X] {{M : code.Rep X}} {{base b d : ℕ}}
    (t : Blue base) {{V : Fin {m} → Node M base}}
    (a : {layout}) (r : Red d)"
        );
        for &(i, j) in &self.edges {
            if let Some(&d) = self.fixed.get(&(i, j)) {
                if name != "short_cell" || i == 1 {
                    out += "\n   ";
                }
                out += &format!(" (fix{i}{j} : Fixed (V {i}) (V {j}) {})", label(d));
            }
        }
        out += " : False := by\n";
        (format!("{module}{key}"), out)
    }
}
