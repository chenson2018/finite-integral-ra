# Reconstructing the Lean proof of nonrepresentability

[CheckedReciprocity.lean](../../CheckedReciprocity.lean) assembles three
theorems in `RACatalog.S0N2.RA79.PairSamples`. Here `M : code.Rep X`
is a labelled representation, and `b` is either blue direction.

* `jointSeparation M k` finds a separator for any jointly red pair of
  end probes, where `k : Blue b`.
* `reciprocity M k` gives the [five equivalent conditions](../rectangle/reciprocity.md)
  for an edge.
* `finiteCrossingGraph M k` gives finite nonempty sides and a single
  finite test beyond which each extreme point belongs to a unique
  class and the graph describes the mixed red edges. It requires
  `Nonempty X`. The number of ordinary points can be infinite.

[CheckedForest.lean](../../CheckedForest.lean) proves acyclicity and
the bound on the number of components. [CheckedCases.lean](../../CheckedCases.lean)
compares two large components and rules out at most three isolated
edges alone. [CheckedPaths.lean](../../CheckedPaths.lean) excludes
connected graphs and branching, and lists the remaining cases.
[CheckedMatching.lean](../../CheckedMatching.lean) forces all components
to be isolated edges. [Nonrepresentable.lean](../../Nonrepresentable.lean)
combines the contradictions for four, five and six edges.

Run from the repository root.

```sh
lake build Solution.Theory.RA79.Nonrepresentable
python3 -B Solution/Theory/RA79/high_triangles/lean/check_generated.py
```

The first command checks the proofs already in the tree. The second
is an independent reproducibility check using the Python standard
library. It runs the generators in a temporary directory and checks
the set and contents of the generated Lean modules used by the theorem.
Neither command invokes a SAT solver.

## What the kernel checks

Each signed variable denotes an equality of labels or its negation.
The symbols 1, −1, 2, −2 of the external tests stand for Lean labels
`d`, `3 - d`, `b`, `7 - b`, where `d` is a chosen red sign.
[ClauseRules.lean](../../ClauseRules.lean) and
[SampleRules.lean](../../SampleRules.lean) provide proofs of the
basic constraints. Each generated theorem makes the sample choices
in Lean, then supplies proofs of the constraints used in the conflict.

[compile_rup.py](compile_rup.py) trims a reverse unit propagation
proof. For each new clause it assumes all its literals false, then
uses earlier clauses with a single remaining possibility until a
clause has none. Only deductions needed for the final contradiction
survive trimming.

[ClauseProof.lean](../../ClauseProof.lean) provides the `closeRup`
tactic. A clause is a function to `False`, taking one input for each
literal. For a positive literal P the input is a proof of P → False.
For a negative literal it is a proof of P. Initial lines give signed
literal numbers for the supplied proofs. Each later line gives a
clause, a zero, then pairs of zero-based indices specifying a previous
clause and the argument left open. An index equal to the clause length
means all arguments are available, giving a contradiction. The final
clause is empty. The tactic constructs ordinary Lean proof terms with
local definitions to share repeated steps. The generator, literal
numbers and deduction hints have no authority to assert a theorem.

## Where the calculations enter

| Generators | Use |
| --- | --- |
| [sampling](sampling.py), [late](late.py), [double](double.py) | Turns, incoming hits, companion marks, signs and exclusions of missed comparisons |
| [transfer_proofs](transfer_proofs.py), [parallel_target](parallel_target.py), [next_direct](next_direct.py), [separated](separated.py) | Separation when both ordered comparisons are red |
| [partner_proofs](partner_proofs.py) | Existence of a partner for each end probe |
| [hidden_partners](hidden_partners.py), [hidden_exclude](hidden_exclude.py) | A joint red edge cannot be missed in both orders |
| [one_way](one_way.py) | A red comparison in just one order is impossible |
| [parallel_six](parallel_six.py), [path_proofs](path_proofs.py) | Terminal matching bound, paths and squares |
| [directed](directed.py), [directed_ten](directed_ten.py) | Long oriented cycles |
| [hexagon_proofs](hexagon_proofs.py), [hexagon_points](hexagon_points.py), [hexagon_external](hexagon_external.py) | Six-cycle orientation and external probes |
| [hex_table](hex_table.py), [hexagon_allowed](hexagon_allowed.py), [hexagon_elimination](hexagon_elimination.py) | Normalized table, eighteen projected profiles and their deletion |
| [parallel_lengths](parallel_lengths.py), [two_tree_proofs](two_tree_proofs.py) | Longest paths and pairs of large components |
| [isolated_three](isolated_three.py) | Four signed targets in three isolated cells |
| [short_profiles](short_profiles.py), [short_cells](short_cells.py), [island_proofs](island_proofs.py) | Connected paths and paths accompanied by isolated edges |
| [paired_cells](paired_cells.py), [long_cells](long_cells.py) | Two large components or one path with seven or eight vertices and an isolated edge |
| [isolated_many](isolated_many.py) | Ordered representatives and successive witnesses for four to six isolated edges |

Two shortcuts change the dependency order of the external calculations.
[Choosing a low companion directly](../parallel/next.md#direct-choice-of-a-companion)
avoids projecting onto seven columns. In [Reciprocity.lean](../../Reciprocity.lean),
`noCompanion` combines the two path tests. If a one-way hit has sign d,
any separated partner of its source must receive d, since the other
sign would make that partner a forbidden companion. One common partner
then rules out two one-way hits of opposite signs. This proves
`unilateral` without a separate enumeration of ordinary profiles.
