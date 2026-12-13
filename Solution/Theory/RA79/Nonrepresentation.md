# Why 79₈₃ has no representation

The [catalog theorem](../../Catalog/Atoms5/S0N2/RA0079.lean) uses
[`RA79.not_representable`](Nonrepresentable.lean). The proof assumes a
representation on an arbitrary nonempty set. It derives a finite graph
from that representation and rules out every possible graph.

## From labelled pairs to a finite graph

The [cycle code](Separator.lean) and the [representation equivalence](../CycleCode.lean)
give a label on every ordered pair of points. Equal points have the
identity label. Distinct points are joined by a red or blue edge, each
with two possible directions. A red triangle must be a directed cycle,
a blue triangle must be transitively ordered, and every mixed triangle
is allowed. Each allowed way to complete an edge to a triangle requires
a third point, called a witness. [CheckLabels.lean](CheckLabels.lean)
formalizes the tests for these requests.

Write `x < y` for a blue edge directed from x to y. A point is high
relative to a finite set if it is above or red to each member. A low
point is below or red to each member. An [end probe](HighStar.lean)
is an ultrafilter that satisfies every finite high test, or every
finite low test. The ultrafilter lets us impose finitely many of its
conditions simultaneously.

We can [sample probes in order](PairSamples.lean), or take a
[joint sample](MixedSamples.lean) whose two coordinates have the
prescribed ultrafilters. Join a high probe H to a low probe L if some
joint sample is red. [Joint separation](CheckedReciprocity.lean) gives a
third probe W with blue comparisons H < W and W < L when W is sampled
last in both tests.

This separation yields a [finite cover by rectangles](CrossTable.lean)
of the red edges between suitable high and low regions. Each rectangle
is a product of two sets with every edge across them red. Membership in
these finitely many sets suffices to determine a probe's neighbours.
[Merging probes with the same neighbours](CrossClasses.lean) on each
side gives the finite [crossing graph](CrossGraph.lean).

## Ruling out the graph

[Component bounds](CheckedBounds.lean) leave single edges and paths on
five to eight vertices, possibly with one extra leaf. [Comparing
components](CheckedPaths.lean) excludes the extra leaf.
[At most one path](PathPairUnique.lean) can be larger than an edge.
[LongCells.lean](LongCells.lean) bounds that path by six vertices and
[MoreShortCells.lean](MoreShortCells.lean) excludes the remaining lengths.
Thus [every component is a single edge](CheckedMatching.lean).

Each such edge is called a cell. The [size bounds](CheckedCases.lean)
leave four, five or six cells. Choose [representatives and a separator](IsolatedOrder.lean)
for each cell. A witness must have consistent labels to these probes.
The tests for [five](Isolated5.lean) and [six](Isolated6.lean) cells
derive contradictions from the required witnesses. For [four](Isolated4.lean)
cells the proof also [uses earlier witnesses as endpoints](IsolatedMixed.lean)
to demand further witnesses.

## Checking and reproducing the proof

From the repository root, build the catalog theorem with Lean.

```sh
lake build Solution.Catalog.Atoms5.S0N2.RA0079
```

The generated files use [`closeRup`](ClauseProof.lean) to reconstruct
deductions by reverse unit propagation. The tactic reads the initial
clauses from the types of Lean proofs. For repeated applications,
`cases4 k r M p_ f_ withIndices "2 4  3 5"` expands to two proofs, one
using `p2 f4` and the other using `p3 f5`.

The final string lists one deduction per line. Each number refers to an
earlier clause, starting at zero and counting the expanded initial proofs
first. For example, if clauses 0 and 1 are `P ∨ Q` and `P ∨ ¬Q`, the line
`1 0` proves `P`. The tactic identifies the opposite occurrences of `Q`
and sees that only `P` remains. Assuming `¬P`, clause 0 forces `Q`, which
contradicts clause 1. The last line must yield a contradiction with no
remaining assumptions. Lean's kernel checks the resulting proof terms.
The build uses only the checked-in Lean sources and the project's Lean
dependencies.

## Regenerating the proofs

From the repository root, repeat the searches and compare all 113
generated modules with the checked-in files.

```sh
cargo run --release --locked --manifest-path certgen/Cargo.toml -- ra79 .
```

The [Rust generator](../../../certgen/src/ra79/mod.rs) uses Varisat,
the SAT solver already linked into `certgen`. The [probe constraints](../../../certgen/src/ra79/constraints/mod.rs)
and [cell tests](../../../certgen/src/ra79/cells/mod.rs) encode possible
labels as Boolean variables. A clause lists alternatives, at least one
of which must hold. For example, a forbidden triangle gives the clause
that at least one of its three labels is absent.

For each contradiction, the [solver interface](../../../certgen/src/ra79/solver.rs)
follows the proof dependencies back to the original clauses. Solving again
with just these clauses often gives a smaller proof. The generator compares
the candidates by counting references in the propagation chains, with an
allowance for the initial premises and the lengths of the learned clauses.
The [Lean generator](../../../certgen/src/ra79/lean/mod.rs) provides a proof
of each premise. The [trace generator](../../../certgen/src/ra79/rup.rs)
works backwards from each conflict to find which assumptions it actually
needs. When that gives a stronger clause, it drops any later references
made redundant by the stronger result.

The [minimizer](../../../certgen/src/ra79/rup/minimize.rs) tries to fold a
clause used only once into the deduction that uses it. It keeps the change
only if unit propagation proves the same conclusion from the combined
premises. Conversely, when many deductions resolve the same two clauses,
it can prove their common consequence once and reuse it. Both changes use
the same proof format checked by `closeRup`.

The comparison follows imports from
[Nonrepresentable.lean](Nonrepresentable.lean) and reports missing, extra,
or changed modules. It leaves the repository untouched by default.

To inspect the inputs or change how Lean proofs are printed without
repeating the SAT searches, save the inputs to a new or empty directory
and replay them.

```sh
certgen/target/release/certgen ra79 . --out /tmp/ra79-inputs
certgen/target/release/certgen ra79 . --from /tmp/ra79-inputs
```

The directory contains one JSON file per search case. These files are
temporary and need not be committed. Append `--write` to any of the
commands above to replace changed generated modules. Then rerun
`lake build Solution.Catalog.Atoms5.S0N2.RA0079` to check the proof.
