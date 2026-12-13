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

## Reproducing the SAT inputs

From the repository root, run the following command to repeat the searches
and check all 113 generated Lean modules. It uses Cargo and the project's
Lean toolchain. [`uv`](https://docs.astral.sh/uv/) supplies a temporary Python
environment with the version of Python-SAT used in the original searches.

```sh
uv run --no-project --python 3.12 --with python-sat==1.9.dev27 \
  lake env cargo run --release --locked --manifest-path certgen/Cargo.toml -- ra79 .
```

If `python3` already has that package, run just the `lake env` command.
The [Rust generator](../../../certgen/src/ra79/mod.rs) runs the searches,
selects the clauses needed for each contradiction, and writes 39 compressed
JSON files to a temporary directory. It uses CaDiCaL 3.0.1 from `lake env`
and Glucose through Python-SAT. A [Python adapter](../../../certgen/src/ra79/adapter.py)
shares the clause enumerators with the Lean generators, so the numbering
of premises agrees on both sides.

The [reproduction check](high_triangles/lean/check_generated.py) copies the
generators and the remaining plain JSON inputs to a fresh directory, adds
the regenerated archives, and compares the generated files byte for byte
with the dependencies of `Nonrepresentable.lean`. The check fails on missing,
extra, or changed files. It leaves the working tree untouched.

To keep the archives for inspection, append `--out /tmp/ra79-inputs` to the
command above. This runs just the input generation stage. Choose an empty
or new directory. The archive writer preserves the original gzip headers.
Byte-for-byte archive reproduction was tested with CPython 3.12 and zlib
1.3. A different compressor can change the gzip bytes without changing the
proof inputs.

To repeat the Lean source comparison with those inputs, run the following
command using only the Python standard library.

```sh
python3 -B Solution/Theory/RA79/high_triangles/lean/check_generated.py /tmp/ra79-inputs
```
