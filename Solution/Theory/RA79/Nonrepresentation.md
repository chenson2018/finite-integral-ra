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
deductions by reverse unit propagation. Starting with Lean proofs of
the initial clauses, the tactic uses hints to build proof terms.
Lean's kernel checks those terms. The build requires neither Python
nor an external solver.

To reproduce the generated Lean files from the saved inputs, run the
[reproduction check](high_triangles/lean/check_generated.py) with Python 3.

```sh
python3 -B Solution/Theory/RA79/high_triangles/lean/check_generated.py
```

The script copies the generators and their inputs to a temporary directory,
runs the generators using the Python standard library, and compares the
output with the generated dependencies of `Nonrepresentable.lean`. It fails
if a file is missing, extra, or differs by even one byte.
