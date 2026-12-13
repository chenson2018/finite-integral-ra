# Nonrepresentability of 79₈₃

**Claim.** The complex algebra of [the catalog entry 79₈₃](../../../Catalog/Atoms5/S0N2/RA0079.lean)
has no representation, even on an infinite base.

[Nonrepresentable.lean](Nonrepresentable.lean) proves this in Lean.
The proof starts with the catalog cycle table, extracts a finite graph
from an arbitrary representation, and rules out all possible graphs.
The finite deductions are ordinary proof terms reconstructed by
[ClauseProof.lean](ClauseProof.lean). The Lean kernel checks the premises
and each deduction. No SAT solver is needed to build the theorem.

## Reproduction

From the repository root run

```sh
lake build Solution.Catalog.Atoms5.S0N2.RA0079
```

The [catalog theorem](../../Catalog/Atoms5/S0N2/RA0079.lean) is
`RACatalog.S0N2.not_representable_ra79`. See the
[reconstruction notes](high_triangles/lean/README.md) for the separate
check that regenerates the Lean files byte for byte.

The earlier external calculations give a second route through the
case analysis, described in section 6. To replay them, run

```sh
bash Solution/Theory/RA79/high_triangles/verify_forest.sh
```

The [script](high_triangles/verify_forest.sh) needs Bash,
Python 3.10 or later with assertions enabled, and GNU C++17 with
libstdc++. It uses the Python standard library. It rebuilds constraints
and checks stored conflict proofs, and separately runs exhaustive
profile calculations. See the [reference output](high_triangles/forest-output.txt)
for the counts from a successful run, with trailing spaces removed.
The linked arguments explain the columns for each test. The older
ordered-triangle searches are unnecessary.

## 1. From the catalog to probes

Assume a representation. By [the network equivalence](../CycleCode.lean)
applied to [the verified code](Separator.lean) there is a nonempty
set of points with a label on every ordered pair. Only equal points
receive identity. The other labels are red + and −, blue < and >.
Reversing a pair negates its red sign or reverses its blue comparison.
Three distinct points satisfy the following rules.

* Every triangle with three red edges is cyclic in the positive direction.
* Every triangle with three blue edges is transitively ordered.
* Every mixture of the two colours is allowed.

For every pair, **every allowed triangle on the pair must have a
witness**. Thus if the label on x,y is d and labels a,b are requested
from x,y respectively to the witness, the test for this request is
`legal(d,b,a)`. [CheckLabels.lean](CheckLabels.lean) proves this exact
test for the four diversity labels. Both colours have independently
reversible directions. Blue transitivity is used only with a blue chord.

A point is high over a finite set if it is above or red to each
member, and low if below or red to each member. For every point,
both red signs lead to points high over any specified finite set,
and likewise low, by [extreme neighbours](Returns.lean). A single
[finite test](Extremes.lean) ensures that a low and a high point
are red or ordered low below high.

Use ultrafilters on the base as probes. An assertion about a
generic sample means that the set satisfying it belongs to the
ultrafilter. Finitely many such assertions at the same probe hold
simultaneously. A high probe contains the high region for each finite
test, and a low probe is defined dually. All these probes are free,
meaning they avoid each fixed point. Each of the four signed target
requirements at an ordinary point gives an end probe by the finite
intersection property, taking unions of finitely many tests.

Write [P,Q] for the label obtained by sampling P first, then Q.
It is the unique label occurring for generic P points against
generic Q points. These labels satisfy triangles in sampling order,
including repeated free probes. The diagonal of a free probe is
blue, since three successive samples cannot have the same red sign
on all forward pairs. Reverse sampling need not give a converse
label. A joint sample is an ultrafilter on tuples with prescribed
marginals. We may sample another probe before or after such a tuple.

A mixed return takes a jointly red high and low sample h,l and
chooses a witness w with h < w < l. The middle marginal is free and
reaches neither end by the finite test above. A separator S for H,L
has [H,S] = < and [L,S] = >. Sampling S last gives both blue sides
of a return. The mark of x at S means [x,S]. Two tools recur.

* A red mark d at a bounded middle forces every high target of
  that sign to have mark > and every low target of that sign to
  have mark <. See [the argument](high_triangles/rectangle/repeated.md#signs-at-a-middle)
  and [the signed bound](MiddleBounds.lean).
* At each sample x of a parent probe one can choose an end probe
  receiving a prescribed red sign from x. Sampling from it after x
  gives a **conditional companion**, the marginal of this second
  sample. Marks to fixed columns pass to the marginal. At a generic
  x one can keep the actual chosen probe with the marginal's
  comparisons to any finite list already fixed. See
  [late sampling](high_triangles/rectangle/hit.md).

The finite tests use these rules, [overlap](CrossOverlap.lean)
where specified, and ordinary witnesses. Witnesses required on
a joint blue side may each use fresh samples with the generic rows
of the two endpoints. On red edges the requested red labels must
respect cyclicity.

## 2. Why the graph is finite

The key reduction is [reciprocity](high_triangles/rectangle/reciprocity.md).
A jointly red high and low pair is exactly a pair with both ordered
comparisons red. Equivalently the pair has a separator, and there are
sets belonging to the two probes with every pair across them red.
Here is the dependency order for the less direct implications.

1. [Two opposite companions](high_triangles/rectangle/double_miss.md)
   cannot both be missed in both orders. The [hit test](high_triangles/rectangle/hit.md)
   and [sign test](high_triangles/rectangle/sign.md) control the
   sign opposite a missed companion. A [mismatch](high_triangles/rectangle/mismatch.md)
   forces a reverse hit.
2. Every pair with both ordered comparisons red is
   [separated](high_triangles/parallel/separated.md). This uses the
   [equal-sign case](high_triangles/parallel/README.md),
   [transfer](high_triangles/rectangle/transfer.md), the
   [ordinary blue pair argument](high_triangles/parallel/blue.md),
   [separation from a target](high_triangles/rectangle/parallel_target.md)
   and [separation at a companion](high_triangles/parallel/next.md).
   The [local form](high_triangles/parallel/local.md) treats a pair
   admitting both joint signs.
3. Every end probe has [a reciprocal partner](high_triangles/rectangle/paired.md).
   The [two-step tests](high_triangles/parallel/turns.md) and
   [incoming test 0](high_triangles/parallel/incoming.md) enter the
   [single-sign](high_triangles/rectangle/unpaired_sign.md),
   [path](high_triangles/rectangle/unpaired_path.md) and
   [partner](high_triangles/rectangle/partner_sign.md) arguments.
4. The [partner restrictions](high_triangles/rectangle/hidden/partners.md)
   exclude [joint red with two blue orders](high_triangles/rectangle/hidden/exclude.md).
   For a one-way crossing use [the forced reverse hit](high_triangles/rectangle/forced.md)
   and [one sign on one-way crossings](high_triangles/parallel/unilateral.md).
   The [first](high_triangles/rectangle/hidden/negative.md) and
   [second](high_triangles/rectangle/hidden/positive.md) red path tests
   give a contradiction.

Now form the bipartite graph of high and low probes, joining opposite
ends exactly for a red comparison. Identify vertices on the same side
when their sets of neighbours coincide. Call the resulting vertices
classes. Every class has a neighbour.

This reduced graph is **finite**, even for an uncountable base.
Indeed separation supplies a red rectangle for each joint red pair.
If no finite collection covered the red pairs beyond any finite
test, the missed pairs would have an ultrafilter limit with high
and low marginals missing their own rectangle. This is the
[compactness step](CrossTable.lean). The finitely many rectangle
memberships partition both ends, and merging equal neighbourhoods
gives the asserted classes. The [independence argument](high_triangles/rectangle/blocks.md)
shows that two probes at the same end with comparable neighbourhoods
have no joint red comparison. In particular each class is blue
internally. This does not prescribe all red directions across classes.

[CheckedReciprocity.lean](CheckedReciprocity.lean) proves this reduction.
In particular `jointSeparation` supplies the hypothesis used in
[CrossTable.lean](CrossTable.lean), and `reciprocity` proves the five
equivalent conditions. The [Lean reconstruction](high_triangles/lean/README.md)
uses two shorter arguments. It splits on the comparison of H and J
in [the companion step](high_triangles/parallel/next.md), and derives
the one-sign rule from the two path tests using a common partner
in [Reciprocity.lean](Reciprocity.lean). The final theorem
`PairSamples.finiteCrossingGraph` uses the following deductions.

* [CrossClasses.lean](CrossClasses.lean) proves finiteness of the
  set of neighbourhoods and independence for comparable ones.
* [CrossGraph.lean](CrossGraph.lean) constructs the two vertex sets,
  proves adjacency independent of representatives and shows that
  every vertex has a neighbour.
* [CrossRegions.lean](CrossRegions.lean) proves that one finite test
  suffices for all sufficiently extreme ordinary points to belong
  to unique classes, with the graph giving their exact mixed red
  edges. Every ordinary label between these regions occurs jointly
  between probes of the corresponding classes.

## 3. Why only a few shapes remain

A path or cycle in this graph uses distinct classes. Its size below
counts vertices. Induced means that the displayed edges are all
the edges among those classes.

* The [path tests](high_triangles/parallel/paths.md) force consistent
  orientations on induced cycles of size at least eight. The
  [directed tests](high_triangles/parallel/cycles/README.md) exclude
  them, with the last step for ten vertices in [CyclePentagon.lean](CyclePentagon.lean).
* An induced six-cycle has a [forced orientation](high_triangles/rectangle/hexagon.md).
  A [partial colouring](high_triangles/rectangle/nohex.md), together
  with [the impossibility of three colours](Four.lean), forces a pair
  of points reaching opposite ends only. This forces
  [one extra isolated edge](high_triangles/rectangle/hexextra.md).
  The [profile check](high_triangles/rectangle/hexfinish.md) on
  these eight classes rules out both possible orientations of the
  remaining same-end comparisons.
* The [component structure](high_triangles/parallel/forest.md)
  now applies everywhere. In particular a square has two adjacent
  vertices of degree three and two of degree two. Both possible
  [extensions of such a square](high_triangles/parallel/nosquare.md)
  are impossible.

[PathOrientationEnd.lean](PathOrientationEnd.lean) reduces acyclicity to
excluding an induced six-cycle. [CheckedForest.lean](CheckedForest.lean)
discharges this last condition. The Lean proofs shorten the larger
calculations in three places.

* A directed path on eleven vertices already gives a contradiction,
  so no separate twelve-cycle test is required. For ten vertices,
  the [direct point test](DirectedTenTypes.lean) avoids first classifying
  every end probe. See [the two reductions](high_triangles/parallel/cycles/README.md#lean-proof).
* For six vertices the [normalized table](HexagonTable.lean) leads
  directly to [eighteen projected profiles](HexagonAllowed.lean).
  See [the five-coordinate proof](high_triangles/rectangle/hexfinish.md#lean-proof).
* [CrossSquare.lean](CrossSquare.lean) needs only the absence of
  induced six-cycles to exclude squares. It starts by choosing
  witnesses to unequal neighbourhoods on both sides.

Thus the reduced graph is a forest. Write s for the number of
components consisting of one edge and t for the number of larger
components. Then **s + 2t ≤ 6**. For this count choose the two
terminal edges of a longest path in each larger component and each
single-edge component. The [leaf sign rule](high_triangles/rectangle/leaves.md)
and a [short walk of joint comparisons](high_triangles/parallel/forest.md#choosing-representatives-directly)
allow the [seven-pair exclusion](high_triangles/parallel/six.md).
[CrossMatching.lean](CrossMatching.lean) proves that any induced
matching of edges with one endpoint of degree one and the other
of degree at most two has size at most six. It applies to the two
choices in one tree as well as to different components.
[PathTreeShape.lean](PathTreeShape.lean) proves the decomposition
into a longest path and leaves. [PathTreeCount.lean](PathTreeCount.lean)
counts the resulting matching. The conclusion for arbitrary bases
is `CrossingGraph.finite_forest` in [CheckedForest.lean](CheckedForest.lean).

Every larger component consists of a longest path on **5, 6, 7 or
8 vertices**, with at most one additional leaf. By the
[shape argument](high_triangles/parallel/forest.md) and
[length tests](high_triangles/parallel/lengths.md), an additional
leaf is possible only for 7 or 8, at position 3 numbering from
zero and reversing the path if necessary.

Several steps at leaves are also formalized under `JointSeparation`.
[CrossLeaf.lean](CrossLeaf.lean) proves the uniform sign rule and
excludes a path of three edges between leaves. At a leaf next to a
vertex of degree two, [LeafMarks.lean](LeafMarks.lean) proves that
the separator of the next edge gives the required blue marks and
that no probe sampled first hits both classes of the terminal edge.
An ordinary point is included by concentrating the first probe at it.

### Further reductions in Lean

[CheckedBounds.lean](CheckedBounds.lean) gives the initial path lengths.
The [ten connected cases](PathDisconnected.lean) fail because an
ordinary point in a specified class would need a target or witness
with an impossible profile. Thus every component has a second
component to compare it with. If a longest path has an extra leaf,
a second large component is impossible by [the pair tests](TwoTrees.lean),
and an isolated edge is impossible by [the long path tests](IslandBounds.lean).
Hence the component is just a path.

[CheckedPaths.lean](CheckedPaths.lean) proves that the graph has at
most 13 vertices, with at most seven on each side. For example, a
path on five vertices can coexist with at most four isolated edges,
giving at most 5 + 2 · 4 vertices. Longer paths have smaller allowances.
Two large components force two paths on five vertices with at most
one isolated edge, or two paths on six with no additional component.
[ShortCells.lean](ShortCells.lean) also excludes a single isolated edge
accompanying a path on five or six vertices.

For one to three isolated edges alone, [IsolatedFew.lean](IsolatedFew.lean)
uses the impossibility of a proper three-colouring of the red graph.
If every point had both signs in a single high class, assigning
one such class to it would give a proper colouring. Take a point
which has no such class. Its two high targets need different cells,
and neither cell can contain a low target of the point. Hence with
at most three cells, both low targets must use the third cell.
[IsolatedThreeRules.lean](IsolatedThreeRules.lean) numbers the cells
in that order. The [finite proof](IsolatedThree.lean) takes the
four targets, the representatives and separators, witnesses at
the separators, and fourteen further demands starting from the
four target edges. The support rules hold at every new sample.
This avoids enumerating the possible separator matrices for this case.

## 4. How witnesses exclude a whole graph

For a fixed graph, record each ordinary point x by its **profile**.
In the basic version, coordinate i is the set of all labels from x
to probes in class i. Record all labels, since even two probes of
one class may see different red directions. Extra coordinates can
record marks at fixed separators. A probe chooses one generic
profile since there are finitely many.

For an edge x to y of label d, every label a in a coordinate at x
must be matched by a label b in the same coordinate at y with
`legal(d,b,a)`. Indeed sample the same column after both points.
The converse coverage of the coordinate at y is required too.
For each legal witness demand a,b on d, there must be a third
profile reachable from these two by a,b respectively. Finally,
every label to a class at x must be realizable from x to a point
of some generic profile of that class. [CheckProfiles.lean](CheckProfiles.lean)
proves these three necessary conditions. [CheckClasses.lean](CheckClasses.lean)
proves the restrictions on colours at the two ends, the requirement
of both red signs at each end, and the generic colour tests from
adjacency and comparable neighbourhoods. Each deletion using these
rules preserves every realized comparison. Further restrictions using
the fixed graph, chosen targets and separators are justified in
the individual checks.

A class losing every candidate for its generic profile is already
a contradiction. In particular the last nonzero number of ordinary
profiles in a computation is not a collection of models.

## 5. Closing the cases in Lean

[PathPairUnique.lean](PathPairUnique.lean) excludes two components
larger than an edge. It compares the profiles on both paths, including
the possible additional isolated edge when both paths have five vertices.
Reversing a five-vertex path normalizes its internal sign. For six
vertices the starting side fixes the orientation, so both relative
signs are tested.

If there is just one larger component, [LongCells.lean](LongCells.lean)
bounds its path by six vertices. [MoreShortCells.lean](MoreShortCells.lean)
excludes the remaining paths on five or six vertices together with
their accompanying isolated edges. [CheckedMatching.lean](CheckedMatching.lean)
therefore forces every component to be an isolated edge. By
[the size bounds](CheckedCases.lean) there are four, five or six.

Call each such edge a cell. [Cell.order](IsolatedOrder.lean) chooses a
high probe Hᵢ, a low probe Lᵢ and a separator Wᵢ for each cell i. Keep
the first cell fixed and sort the others by their comparisons with it.
This lets the finite deductions use the order without assuming any
symmetry of a hypothetical representation.

For each of Hᵢ and Lᵢ paired with Wᵢ, demand a witness for each of
the four choices of two red signs. Do the same for Hᵢ paired with
Lⱼ whenever i and j differ. These pairs are blue, so both red signs
on each leg are available independently. Record the possible labels
to every class at each witness. The [profile rules](ShortCellRules.lean)
force compatibility with both of its endpoints.

For [five](Isolated5.lean) and [six](Isolated6.lean) cells, also
demand witnesses from H₀ and each Lⱼ outside its cell, with either
red sign from H₀ and the low blue direction from Lⱼ.
[Four cells](Isolated4.lean) need a further step in this proof.
Use those mixed demands for every pair of different cells, and
also request the high blue direction from Hᵢ and either red sign
from Lⱼ for every i and j. Then **use the earlier witnesses as
endpoints**. For each of the 32 witnesses at a separator, take
each representative on the same side as the original endpoint.
Demand either red sign from the witness and the corresponding blue
direction from the representative. This is legal even without
knowing the edge between the new endpoints. The representative is
free, so sampling it last avoids equality, and every mixed triangle
is allowed. [mixedDemand](IsolatedMixed.lean) proves this step.

The [generator](high_triangles/lean/isolated_many.py) retains the
premises used in each contradiction. The three contradictions combine
in [Nonrepresentable.lean](Nonrepresentable.lean), where the only
cardinality split concerns the set of cells.

## 6. Alternative exhaustion by external calculations

The following cases exhaust the finite, nonempty reduced forests.
All mentions of isolated edges refer to components with two vertices.

| Case | Reason for exclusion |
| --- | --- |
| Only isolated edges | [Complete components](high_triangles/rectangle/complete.md) and [the isolated-edge calculation](high_triangles/rectangle/isolated.md) exclude one through six. |
| At least two larger trees | [The two-tree tests](high_triangles/rectangle/two_trees.md) leave only two five-vertex paths with leaves at opposite ends, with zero or one isolated edge, or two six-vertex paths alone. [Paired five-vertex paths](high_triangles/rectangle/paired_paths.md) and [paired six-vertex paths](high_triangles/parallel/sixes.md) exclude these. |
| One larger tree, no isolated edges | The [connected calculation](high_triangles/parallel/short.md) covers every permitted path and extra leaf. |
| One larger tree, longest path on five vertices | [Short paths](high_triangles/rectangle/shortpaths.md) and [the five-vertex calculation](high_triangles/rectangle/pathmarks.md) exclude one through four isolated edges. |
| One larger tree, longest path on six vertices | [Short paths](high_triangles/rectangle/shortpaths.md) exclude one isolated edge. [Two isolated edges](high_triangles/rectangle/six_two.md) are excluded separately. [The longer path tests](high_triangles/parallel/islands.md) exclude three or more. |
| One larger tree, longest path on seven or eight vertices | [The longer path tests](high_triangles/parallel/islands.md) exclude any positive number of isolated edges, including when an extra leaf is present. |

This contradicts the existence of the graph forced by a representation.
The argument places no bound on the number of ordinary points and
does not assume a finite representation property.
