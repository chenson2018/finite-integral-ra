# Nonrepresentability of 79₈₃

Lean proves that the catalog algebra `RACatalog.S0N2.ra79` has **no
representation on any base**. The [catalog theorem](../../Catalog/Atoms5/S0N2/RA0079.lean)
is `RACatalog.S0N2.not_representable_ra79`. Its [proof](Nonrepresentable.lean)
applies the network equivalence to the [verified cycle table](Separator.lean)
and derives a contradiction from the witness requirements.

The reduction starts with an arbitrary nonempty base and constructs a
[finite forest](CheckedForest.lean) of classes at the two ends. It must
be a [disconnected union of paths](CheckedPaths.lean) with at most
13 vertices in all and at most seven on either side. These bounds
count classes of probes. The original base may be infinite.

The theorems `CrossingGraph.remaining` and
[`CrossingGraph.pair_cases`](CheckedCases.lean) give the following list.
Count each path by its number of vertices and call a path on two
vertices an isolated edge.

* Four, five or six isolated edges alone.
* One longer path and some isolated edges. A path on five vertices needs
  two to four isolated edges. A path on six needs two. A path on seven
  or eight needs one.
* Two paths on five vertices with their leaves on opposite sides,
  possibly with one isolated edge, or two paths on six vertices alone.

[PathPairUnique.lean](PathPairUnique.lean) excludes two longer paths.
[LongCells.lean](LongCells.lean) and [MoreShortCells.lean](MoreShortCells.lean)
exclude a single longer path. Thus [every component is an isolated
edge](CheckedMatching.lean). The cases of [four](Isolated4.lean),
[five](Isolated5.lean) and [six](Isolated6.lean) edges each contradict
the existence of required witnesses.

From the repository root, run the first command to check the theorem.
The second checks the additional exploratory results. The third
reproduces the generated Lean proof modules from stored hints.

```sh
lake build Solution.Catalog.Atoms5.S0N2.RA0079
lake build Solution.Theory.RA79.All
python3 -B Solution/Theory/RA79/high_triangles/lean/check_generated.py
```

See [the proof and its dependency order](Nonrepresentation.md) for the
prerequisites and the role of each check. [CheckLabels.lean](CheckLabels.lean)
connects the signed labels used in the checks to the catalog.
[CheckedReciprocity.lean](CheckedReciprocity.lean) proves separation
and assembles the reduction in `PairSamples.finiteCrossingGraph`.
See [the proof reconstruction notes](high_triangles/lean/README.md)
for reproducibility. [CrossLeaf.lean](CrossLeaf.lean) gives restrictions
at leaves. [CrossMatching.lean](CrossMatching.lean) bounds an induced
matching of terminal edges by six. [PathDegree.lean](PathDegree.lean)
bounds the degree by three using the exclusion of an induced six-cycle.
[CheckProfiles.lean](CheckProfiles.lean) proves the underlying rules
for eliminating impossible profiles.

## Earlier results and auxiliary arguments

The notes below record individual steps and other approaches. Statements
about what remains open in these notes refer to the scope of the
individual argument.

Write `x → y` for a forward red edge (label 1) and `x < y` for a forward blue edge
(label 3). The reverse labels are 2 and 4. Blue need not be transitive on the
whole base. A **block** has no directed red path of length two. Equivalently,
each vertex lacks at least one of the two red directions within that set.

## Main consequences

* [A finite table of all mixed red edges](high_triangles/rectangle/reciprocity.md).
  For sufficiently high and low points, membership in finitely
  many sets determines exactly which pairs are red. Every marked
  rectangle also has a bounded blue chain supplying common middles.
  The proof excludes [two missed comparisons](high_triangles/rectangle/hidden/exclude.md)
  and a [one-way hit](high_triangles/rectangle/hidden/positive.md)
  using [Lean proofs](CheckedReciprocity.lean). Lean proves the
  resulting compactness theorem in [CrossTable.lean](CrossTable.lean).
  This result controls the presence of red across the ends.
  The table alone leaves red directions and witness choices undetermined.

* [At most 23 different rows and 23 different columns](high_triangles/parallel/traces.md)
  remain after merging equal neighbourhoods. Each has at most
  six neighbours. Comparable rows force independence, including for
  [ordinary points](CrossRows.lean). Thus each class is a blue chain.
  [At most six pairs of classes](high_triangles/rectangle/blocks.md)
  can carry both red signs on the same pair of probes. Those pairs
  share no endpoint, and all crossings between distinct pairs are
  blue. All other cells split into finitely many constant labels.
* [Path restrictions](high_triangles/parallel/paths.md) and
  [cycle exclusions](high_triangles/parallel/cycles/README.md)
  rule out induced cycles of length at least eight. In the ten-cycle
  case the external checks constrain **every ordinary point** to one
  of five classes. [CyclePentagon.lean](CyclePentagon.lean) derives
  the contradiction from restrictions on comparisons between classes.
* [Six-cycles](high_triangles/rectangle/hexfinish.md) and
  [squares](high_triangles/parallel/nosquare.md) are also excluded
  in the reduced graph. Thus **the reduced graph is a forest**.
  Each [component](high_triangles/parallel/forest.md) consists of
  a path with possible extra leaves. Counting isolated edges once
  and larger components twice gives a total of at most six.
  [At least one component](high_triangles/rectangle/isolated.md)
  must have a path on five or more vertices. The
  [final case analysis](Nonrepresentation.md#5-exhaustion) excludes
  all the shapes allowed by these bounds.

* [Every end probe has a reciprocal partner](high_triangles/rectangle/paired.md).
  Each high probe has a low partner with a red comparison in both
  sampling orders, and conversely. A probe without a partner would
  have [one sign](high_triangles/rectangle/unpaired_sign.md) and
  [only paired targets](high_triangles/rectangle/unpaired_path.md).
  The [forced signs at their partners](high_triangles/rectangle/partner_sign.md)
  then contradict the requirements for witnesses.
* [Every reciprocal pair is separated](high_triangles/parallel/separated.md).
  One middle probe lies above the high samples and below the low
  samples when drawn last. If both red directions occur jointly,
  [every return separates](high_triangles/parallel/local.md).
  For opposite ordered signs the [separators see one another in
  blue](high_triangles/rectangle/repeated.md) in ordered comparisons.
* [Simultaneous covers at both ends](high_triangles/rectangle/active_cover.md).
  At most fifteen fixed low blue chains suffice to give each point
  in a high region an entire chain of red neighbours. The dual holds
  too. A second finite cover keeps a bounded chain of common middles
  for each rectangle. [MiddleCover.lean](MiddleCover.lean) proves
  this last step from separated partners. There is no size bound
  claimed for this second cover. The preceding pairing and separation
  arguments use external checks.

* [A constant red rectangle on any base](high_triangles/rectangle/uniform.md).
  Two blue chains meet every finite test at opposite ends and have
  a single red direction across them, even for uncountable bases.
  [A separated companion](high_triangles/parallel/next.md) ensures
  that the same chains can have a third, bounded blue chain supplying
  infinitely many common middles for each finite selection.
  [ConstantMiddles.lean](ConstantMiddles.lean) proves the extraction.
  The proof uses a [two-colour matrix argument](high_triangles/rectangle/density.md),
  the [unpaired source restrictions](high_triangles/rectangle/source_partner.md)
  and the finite component calculations below.

* [Opposite ordered signs are unavoidable](high_triangles/parallel/extra.md).
  Every representation has high and low probes H,L with H to L
  positive and L to H negative, up to reversing red. On a countable
  base there are two infinite blue chains escaping toward opposite
  ends with **all red arrows between them in one direction**.
  [ConstantChains.lean](ConstantChains.lean) proves the extraction.
  The existence of the probes uses external finite checks. The
  last step handles [one extra class](high_triangles/parallel/halves.md)
  of probes with no reciprocal partner using
  [both signs within each paired component](high_triangles/parallel/partners.md).
* [Every end probe sends a crossing](high_triangles/rectangle/hit.md).
  At each end a finite list of probes from the opposite end detects
  an entire ordinary region by red comparisons.
  [OneEndCover.lean](OneEndCover.lean) proves this compactness
  step. [The sign rule](high_triangles/rectangle/sign.md)
  restricts the possible misses, and
  [two mismatches](high_triangles/rectangle/crossmark.md) force
  two separated pairs.
* Earlier restrictions on [reciprocal pairs without a rectangle](high_triangles/rectangle/directed.md)
  forced a distinguished receiving end with a four-colourable region.
  The [high neighbours](high_triangles/rectangle/late.md) of a low
  receiving probe form a blue chain after restriction. Both endpoints
  [have separated partners](high_triangles/rectangle/split.md).
* [Three cyclic colours](high_triangles/three_colours/README.md)
  restrict the six ordered comparisons among probes of distinct colours.

* [A constant sign and a common middle](high_triangles/rectangle/refinement.md).
  [Separation and opposite signs](high_triangles/rectangle/opposite.md)
  hold simultaneously without a colour assumption. On a countable
  base the two chains with a single red direction also admit a
  bounded third chain supplying common blue middles for every
  finite selection from the first two.
  [ConstantMiddles.lean](ConstantMiddles.lean) proves this extraction.
  [RefineProbes.lean](RefineProbes.lean) gives a simultaneous
  selection principle for countably many probes. The implication
  uses the [five- and six-component tests](high_triangles/parallel/large.md).
* [One-way crossings](high_triangles/parallel/turns.md) cannot form
  a two-step path among probes with no reciprocal partner. At each
  probe [one sign of conditional companions](high_triangles/rectangle/missed.md)
  always yields an ordered crossing in at least one direction.

* [A finite cover of every joint mixed contact](high_triangles/rectangle/limit.md).
  One finite list of high and low pairs detects all mixed red edges
  between two sufficiently far regions. At least one endpoint hits
  an opposite probe on the list. [MixedCover.lean](MixedCover.lean)
  gives the compactness argument from the external four-miss test.
* [Every reciprocal endpoint has a separated partner](high_triangles/rectangle/unpaired.md)
  if every region at both ends needs at least four colours.
  The proof uses a triangle forced by external finite checks and
  [a red and a blue witness](TwoMiddles.lean) to exclude it.
  [The possible partners](high_triangles/rectangle/alternative.md)
  are further restricted if the original pair itself has no separator.
  [Contact with the other endpoint](high_triangles/rectangle/contact.md)
  then forces a rectangle with constant sign.

* [Simultaneous low chains](high_triangles/rectangle/active_cover.md).
  If every region at both ends needs five colours, there are at most
  fifteen low blue chains, each meeting every low test. Every point
  in one high region is red to an entire chain on this list.
  [ActiveRectangles.lean](ActiveRectangles.lean) proves the selection
  step given the external four-pair and separation results.

* [Fifteen partners suffice](high_triangles/alignment/fifteen.md).
  A high and a low probe are reciprocal if sampling in either order
  gives red. Select at most fifteen reciprocal pairs. Every reciprocal
  pair sends a red comparison from one endpoint to the opposite
  endpoint of a selected pair. For the separated pairs described
  below, another list of at most fifteen low probes gives an entire
  red rectangle with each participating high probe. The two
  four-pair calculations are external. [FifteenPartners.lean](FifteenPartners.lean)
  proves the two cover implications. [UniformTails.lean](UniformTails.lean)
  and a [transfer argument](high_triangles/rectangle/transfer.md)
  give [simultaneous rectangles along signed tails](high_triangles/rectangle/tails.md).
  For pairs admitting a return which fails to separate them, the
  [first list can be reduced to three](high_triangles/alignment/fibres.md).
  The smaller [three-pair tests](high_triangles/alignment/staircase.md)
  and [local cover](high_triangles/alignment/residual_cover.md)
  give bounds of two per ordered pair of ordinary colours.
* [Comparisons between reciprocal pairs](high_triangles/alignment/iso.md).
  Suppose three such pairs have only blue comparisons between
  unmatched endpoints at opposite ends. Each pair must have a red
  comparison at the same end with another pair. The tests also
  [restrict the middles for two pairs](high_triangles/alignment/two.md).
  If no reciprocal pair belongs to a triangle of joint red contacts
  among end probes, there are [at most six components](high_triangles/incident/README.md)
  of reciprocal pairs. The same bound holds for [components containing
  a pair with equal signs](high_triangles/parallel/six.md) without this
  triangle hypothesis.
* [A common blue middle across a red rectangle](high_triangles/rectangle/bridge.md).
  There are two sets A,B meeting all high and all low tests respectively,
  with every pair across the sets red. For any finite subsets of A and B,
  infinitely many points lie above the selected points of A and below
  the selected points of B in blue. These middle points can all be
  taken from a fixed set C between two ordinary bounds. The three sets
  A,B,C can be chosen as pairwise disjoint blue chains.
  [CommonMiddles.lean](CommonMiddles.lean) proves this implication
  from the marks of the middle using [UniformRed.lean](UniformRed.lean).
  The existence argument uses two further external certificates.
* [Red comparisons in both orders for one high and one low probe](high_triangles/reciprocal.md).
  Any representation contains two infinite blue chains running in
  opposite directions, with all cross-pairs red. The direction of
  the red arrows is constant or switches along the diagonal. Both
  chains can pass any prescribed sequence of finite tests at their
  respective ends. [CrossLadder.lean](CrossLadder.lean) proves the
  extraction from reciprocal probes. Their existence follows from
  the ordered triangle theorem below and external calculations.
  [Two successive crossings force reciprocity](high_triangles/alignment/crossing.md).
  Without two successive crossings, [three cyclic colours](high_triangles/nopath/README.md)
  arise at each end, and [ordinary witnesses](high_triangles/palette/README.md)
  rule out every alignment. Run both `high_triangles/verify_ordered.sh`
  and `high_triangles/verify_mixed.sh` from this directory.
* [Restrictions on mixed neighbourhoods](high_triangles/alignment/paths.md).
  Among high probes admitting a joint red comparison to the same
  low probe, the graph of joint red comparisons is bipartite.
  [Equal signs across the ends](high_triangles/parallel/README.md)
  force a rectangle of ordinary red pairs. If no reciprocal pair
  has a common joint red neighbour, the reciprocal graph has
  [complete bipartite components](high_triangles/alignment/components.md).
  At either end alone, [a clique of joint contacts](high_triangles/square/clique.md)
  has at most five members.

* [A red triangle occurs in ordered samples at each end](high_triangles/ordered_triangle.md).
  There are fixed high probes X,Y,Z with X hitting both Y and Z,
  and Y hitting Z. Thus the test for each point may depend on all
  preceding choices. The reverse comparisons remain unspecified.
  This computer-assisted argument outside Lean uses the
  [ordered graph reduction](high_triangles/strict/README.md)
  and [exclusion of bipartite ordered graphs](high_triangles/bipartite/weak.md).
  Run `bash Solution/Theory/RA79/high_triangles/verify_ordered.sh`.

* [A blue matching between triangles at opposite ends](high_triangles/matching/README.md).
  Even with separate joint samples for every red edge, four pairwise
  red probes cannot split [three and one](high_triangles/alignment/common.md)
  or [two and two](high_triangles/square/README.md) between the ends.
  [BlueMatching.lean](BlueMatching.lean) deduces the matching from
  these exclusions. Each matched pair has sets on which **every**
  comparison goes from low to high in blue. If all six other pairs
  have red contact, their signs must agree with a single cyclic order
  of the matched pairs. The two exclusions and cyclic sign calculation
  use unit propagation certificates outside Lean. At equality the six
  red supports cover every ordinary point.
  [UniformBlue.lean](UniformBlue.lean) also gives one low region
  where every point is below an entire one of three fixed high sets.
* [A second order or forced comparisons across the ends](high_triangles/strict/forced.md).
  If no two high probes hit each other and share a target, one of
  the three has a sign for which every conditional low companion
  is red in both sampling orders. [OneWay.lean](OneWay.lean) proves
  a related implication for a single missing reverse comparison.
  The source then hits every conditional low companion of the sign
  opposite its outgoing arrow.
* [Finite covers of signed tails](high_triangles/alignment/targets.md).
  Arbitrarily far out at one end there are points x such that finitely
  many low supports cover a final segment of a signed red neighbourhood
  of x. The sign can be fixed throughout. See also the
  [cofinality bounds](cofinal.md).
* [Ordered red hits cross the ends in both directions](high_triangles/alignment/both.md).
  Sample a high probe first and a low probe second. Some choice gives
  a red comparison. The same is true sampling low first, possibly for
  different probes. The computer-assisted argument outside Lean uses
  a single ordinary witness in each of six tests. In Lean,
  [SilentPairs.lean](SilentPairs.lean) and [CyclicCover.lean](CyclicCover.lean)
  give an earlier dichotomy. At either end there is an ordered hit across
  the ends or three probes with all six ordered comparisons red. Such
  a triple hits every support at its own end and gives simultaneous
  ordinary red triangles beyond every test.
* [Three silent probes determine the entire high end](high_triangles/alignment/spread.md).
  If every high region needs four colours, finitely many low supports
  together leave a two-colourable remainder on a high region. In Lean,
  [SilentTwins.lean](SilentTwins.lean) proves that noncontact is
  transitive among probes with no outgoing crossing.
  [SilentColours.lean](SilentColours.lean) shows how a red triangle
  among them determines their colours and arrow directions.
  [SilentTypes.lean](SilentTypes.lean) derives six possible types of
  ordinary points when the whole end is silent. [CrossOverlap.lean](CrossOverlap.lean)
  proves a witness rule for overlapping red supports without a silence
  assumption.
* [A triangle with its third vertex sampled last](high_triangles/last/README.md)
  follows if every high region needs at least five colours. Under this
  condition a single fixed high support contains red edges beyond every
  test. This further reduction uses a separate finite check outside Lean.

* [Red triangles occur at each end](high_triangles/README.md).
  Fix either blue direction and a finite test F. There are three
  points x → y → z → x, each red to or above every member of F.
  This computer-assisted theorem gives all three points simultaneously
  in the original representation. [HighTests.lean](HighTests.lean)
  and [PentagonApply.lean](PentagonApply.lean) give two steps in Lean.
  Three high probes have red contacts on every pair, possibly with
  different joint samples. The red graph on points passing any such test
  needs at least three colours. It also shows how to replace any test
  by one drawn entirely from a prescribed high region.
* [CompleteEnd.lean](CompleteEnd.lean) gives a restriction on either
  blue end. Take all points that are red to or above every point of
  some fixed finite test. If the red graph there admits a proper
  two-colouring, enlarging the test makes that graph **complete
  bipartite**. In particular, every pair across the two resulting
  blue chains is red. [BipartiteEnd.lean](BipartiteEnd.lean) proves
  the comparison for two probes. The step to ordinary points in
  `BipartiteEnd.uniformRegion` gives one finite test for all probes,
  including an infinite family. [MiddleColour.lean](MiddleColour.lean)
  shows how this colouring constrains the middle of a blue return.
* [Three high probes](three_hits/README.md) suffice at each end to
  hit all high supports in ordered comparisons, even if infinitely many
  occur. The proof uses a finite check outside Lean, improving the
  bound of four in Lean below. [A separate calculation](high_cycles/README.md)
  excludes a cycle of five high probes when consecutive pairs are red
  in both sampling orders and nonconsecutive pairs blue in both.
  [ReturnWall.lean](ReturnWall.lean) formalizes a related obstruction.
  One return starting at a late sample can force the same middle to
  be red to three points on a directed red path, which is impossible.
* [One-sided finite checks](ordinary_anchors/single/README.md)
  force a **fixed ordinary neighbour for an infinite red–blue
  alternation at each blue end**. Failure at one end would leave
  between four and six supports there. The calculations exclude
  [four](ordinary_anchors/single/four.md),
  [five](ordinary_anchors/single/five.md) and
  [six](ordinary_anchors/single/README.md) separately. Choose
  the end first. Two points p,z can be chosen before any test,
  and in a single signed red neighbourhood of p the two colours
  from z occur beyond every point. The computation excluding all cases
  without this property runs outside Lean. [FixedWord.lean](FixedWord.lean)
  proves this formulation equivalent to fixed anchoring and derives
  arbitrary infinite binary words in the original representation.
  For any linear order, one extension supplies both choices at each
  position simultaneously, with both p and z still original points.

* [ReturnControl.lean](ReturnControl.lean) constrains the two probes
  used to write such a word. Suppose p sends a red arrow to both kinds
  of samples. Either both probes receive the same red label from every
  sufficiently late point sending to p, or one letter obeys the
  following rule. For every occurrence of this letter and every
  prescribed finite list of points in its support, returns to those
  points exist and every possible middle is blue to p. The list
  may depend on the set of earlier terms. See
  `FixedAnchor.returnAlternative` and `EndColumn.controlledWord`.
* [TailForcing.lean](TailForcing.lean) proves a short rule. If a high
  support contains p and misses u with p < u, it contains a whole
  final segment of one signed neighbourhood of u. [ThreeHits.lean](ThreeHits.lean)
  uses this to hit all but one support in any finite list with just
  three high points. In particular **at most seven** supports occur
  at either end without a fixed neighbour there. The
  [row argument](SevenRows.lean) in [SevenPartition.lean](SevenPartition.lean)
  reduces this to **six in Lean**, without any assumption about the
  opposite end. See theorem `UnsignedEnd.atMostSixAtEnd`. An independent
  [calculation](ordinary_anchors/tails/seven.md) uses 135 cases. A
  [hand proof outside Lean](ordinary_anchors/tails/bound.md) gives a
  general bound of three times the maximum number of distinct supports
  hit by a high sample.
* [HighStar.lean](HighStar.lean) gives an unconditional result. At
  each end four ultrafilters suffice to meet **all** supports there,
  even an infinite family. Sampling the first three before any target
  gives some red comparison except possibly for the support of the
  central probe itself. The fourth handles this exception. See
  `PairSamples.fourAtEnd`.
* A [separate computer-assisted proof](end_signs/README.md) gives a
  choice at **each end**. Either a single probe has infinitely many
  ordinary contacts of each red sign, or for every m two probes of
  different supports share a single red sign at m ordinary points.
  The second case allows all m points to serve as fixed neighbours
  for every binary word simultaneously.

* [Window.lean](Window.lean) proves a restriction on **blue paths
  between two signed red neighbourhoods**. For b < a, consider a path
  b < g < c < d < a where g,c have the same red sign from a and c,d
  have the same red sign from b. Either sign determines the other
  across all such paths. A path also forces every midpoint w in
  a < w < z with z < b of the prescribed sign at a to have the
  opposite sign at b. [ReturnedExample.lean](ReturnedExample.lean)
  checks a nine-point drawing with incompatible paths. All triangles
  are legal and every red edge has blue paths in both directions,
  so these two conditions alone do not suffice for extension.
  [ColumnWindow.lean](ColumnWindow.lean) gives the same partial matching
  restriction on the array of ordered samples from probes.
* [SignedCover.lean](SignedCover.lean) proves **at least five signed
  columns** are needed to give every point both red signs. The direct
  proof also works for arbitrary choices of two distinct targets per
  point satisfying the red-edge inequalities. [A separate finite
  calculation](SignedColumns.md) improves this to **six at each end**.
* [AnchoredAlternation.lean](AnchoredAlternation.lean) gives a mechanism
  for finding a common signed red neighbour for every finite prefix
  of an alternating chain, and a bound of six columns in its absence.
  [The computer-assisted proof](AnchoredAlternation.md) obtains this
  pattern in **each blue direction**. The neighbour may depend on the
  prefix. The two labels can be opposite red signs.
* A [second computation](unsigned_anchors/README.md) forces **red
  and blue** with a common signed red neighbour for each finite prefix
  at **at least one end**. [AnchoredColours.lean](AnchoredColours.lean)
  proves the infinite step from the two probes. The common neighbour
  works for any finite selection of terms, even across the different
  tests.
* [AnchoredWord.lean](AnchoredWord.lean) takes the preceding conclusion
  as a hypothesis. For any linear order coloured red and blue, an extension
  contains that chain with the prescribed colours from one original point
  and a single common signed red neighbour. Every finite diagram in the
  extension already occurs in the original network.
* [FixedAnchor.lean](FixedAnchor.lean) and [TwelvePoints.lean](TwelvePoints.lean)
  prove a bound if the same neighbour cannot serve the entire infinite
  chain. There are then at most 12 distinct unsigned supports at that end.
  A red triangle with three witnesses on each edge meets every extreme
  support, and a repeated sign at any of these points would suffice.
  This first bounds the number by 24. [SixPointTest.lean](SixPointTest.lean)
  then uses the finiteness of the list to halve the test size.
* [ManyAnchors.lean](ManyAnchors.lean) and [Alphabet.lean](Alphabet.lean)
  prove a stronger conclusion if **one end has infinitely many unsigned
  supports**. There is an infinite set of ordinary points from which any
  finite selection can serve as common neighbours, all with the same red
  sign. Once they are selected, a blue chain of observers distinguishes
  countably many letters. Every infinite word can be realized by another
  blue chain in the original network, testing any finite set of observers
  at each step. An observer reports one of three labels according as its
  index is above, equal to or below the letter. The last two responses
  differ in colour. See `orderedAlphabet`.
* [BlockDensity.lean](BlockDensity.lean) proves that in any nonempty
  finite list of blocks, some point belongs to strictly fewer than half.
  Every directed red four-cycle meets each block in at most two points.
  For any chosen block there is such a cycle meeting it at most once.
  [ReturnMatching.lean](ReturnMatching.lean) applies this to simultaneous
  red contacts between high and low probes. Eight contacts with all
  high supports distinct and all low supports distinct force a single
  fixed anchor at one or both ends. Otherwise each point misses both
  endpoints of at least four contacts, so lies in at least four of the
  eight middle blocks of the associated returns.
  A [separate computation](SevenSupports.md) shows seven such
  contacts suffice. In fact, given any seven probes avoiding each fixed
  point eventually, some point belongs to at most two of their supports.
* [Eleven.lean](Eleven.lean) proves a bound of **eleven at each end**
  if neither end supplies a fixed anchor. At equality in the twelve
  bound, [TightSix.lean](TightSix.lean) rules out repeated hits on the
  six points. [EndWeights.lean](EndWeights.lean) bounds the number of
  high probes hitting a given low support by four, and by two if both
  signs from any of them hit that support. Counting two returns per
  high probe then contradicts the strict half bound. This proof uses
  no external computation.
* [Ten.lean](Ten.lean) improves the bound to **ten** under the same
  hypotheses. For each high support join the two low targets of a
  representative by an edge. [IncidenceCut.lean](IncidenceCut.lean),
  [IncidenceCount.lean](IncidenceCount.lean) and
  [IncomingCapacity.lean](IncomingCapacity.lean) bound the number
  of incoming incidences at one low support, even counting a loop
  twice. [LowEndpoints.lean](LowEndpoints.lean) gives maximum degree
  four. The six-point test would place each of eleven edges inside four
  vertices containing at least seven edges, and more if the edge is
  repeated. [DenseFour.lean](DenseFour.lean) proves this impossible.
  [The proof notes](ordinary_anchors/eleven.md) give the details.
  A [separate computation and hand proof](ordinary_anchors/ten/README.md)
  improve the bound to **nine**.
* Further computer-assisted arguments outside Lean restrict the case
  where neither end admits a fixed anchor to **five or six
  unsigned supports at each end**. These numbers count supports only.
  A [one-sided calculation with extensions](ordinary_anchors/allfour/README.md)
  rules out four. [Nine high supports](ordinary_anchors/incidences/nine.md)
  fail a test on directed red paths. [Eight high supports](ordinary_anchors/incidences/eight.md)
  would give three pairs and two exceptional indices. Changing one
  representative yields a contradiction.
  [Seven high supports](ordinary_anchors/incidences/seven.md) fail
  the corresponding test with red signs retained.
  [AlternateRow.lean](AlternateRow.lean) proves the restriction on
  replacement representatives. The nine-class proof works on any
  selection of nine, so the ten-class calculation can be omitted.
  The [five](ordinary_anchors/allfive/README.md) and
  [six](ordinary_anchors/incidences/six.md) calculations close the
  remaining cases.
* [BlueClique.lean](BlueClique.lean) proves that without an infinite
  array where xᵢ < yⱼ holds exactly for i = j, the red neighbourhoods
  across two opposite extreme sets take only finitely many values.
  The [independent computation](BlueClique.md) forces such an array.
  A [stronger check](MatchingShapes.md) forces either opposite chain
  directions with red off-diagonal entries, or equal directions with
  reverse blue on one side of the diagonal and red on the other.
  [PairSamples.lean](PairSamples.lean), [SampleMatching.lean](SampleMatching.lean)
  and [IntermediateSamples.lean](IntermediateSamples.lean) verify the
  sampling rules and the passage to an infinite array.
  These additional computations are outside Lean.

* [`catalogRedBlue`](ForcedRedBlue.lean) forces **infinite red–blue
  alternation in the original network**. There is a blue chain
  x₀, y₀, x₁, y₁, … in one direction and a vertex z with the same
  red sign to every xᵢ and the chain's blue direction to every yᵢ.
  This excludes representations where membership in every red
  neighbourhood eventually stabilizes along each blue chain.
  The [first proof](#infinite-alternation-at-one-end) forces different
  labels. The [stronger argument](#forcing-the-two-colours-to-differ)
  also excludes the possibility that all alternation consists of
  reversals of a red arrow.

* [`catalogJointRoots`](JointOrders.lean) gives **three simultaneous
  blue chains of every finite size in the original network**. Up to
  reversing the colours independently, pᵢ → xⱼ and yⱼ → pᵢ for all
  i,j, while xᵢ → yⱼ for i ≤ j and xᵢ < yⱼ for i > j. Each chain
  has a fixed direction independent of size. In particular this
  forces arbitrarily large complete cyclic red tripartite graphs
  by taking early x's and late y's.
  [`extendJointRoots`](JointOrders.lean) realizes the three chains
  in one extension for any prescribed linear order.
  [`extendJointUniform`](JointUniform.lean) also makes each chain
  uniform over the original points while retaining infinitely many
  [gaps](#gaps-in-blue-intervals) at every member of one whole chain.
  See [the argument for simultaneous roots](#arbitrarily-many-simultaneous-roots).

* [`catalogFiniteRoots`](OrderedRoot.lean) proves that **every nonempty
  saturated network contains arbitrarily large finite half-graphs
  with a single common red neighbour**. The [proof](#forcing-a-common-root)
  first forces an infinite rooted half-graph in an extension
  ([`forcedRoot`](ForcedRoot.lean)), then transfers every finite part
  to the original network. [`representable_iff_orderedRoot`](OrderedRoot.lean)
  allows any prescribed linear order in the rooted representation.

* [`catalogRootOrExtremeMixed`](ExtremeMixed.lean) proves that either
  **a half-graph has a common red neighbour in an extension, or the
  original network has a half-graph with opposite chain directions
  and an extreme second chain**. The [proof](#rooted-or-mixed-half-graphs)
  isolates two precise sources of the mixed alternative.
  [`representable_iff_orderedRootOrMixed`](OrderedRootOrMixed.lean)
  allows any prescribed linear order in both alternatives.
* [`catalogHalfGraph`](ForcedHalfGraph.lean) proves that **every
  nonempty saturated network contains two blue chains with xᵢ red
  to yⱼ exactly when i ≤ j**. The red label is fixed, as is the
  blue label on the other half. The [proof](#why-every-representation-contains-a-half-graph)
  uses four successive returns and a shortcut on five. All results
  below assuming the absence of a half-graph describe intermediate
  steps or earlier conditional arguments.
* [`catalogNonaligned`](ForcedNonaligned.lean) strengthens this in
  the original network. **At least one chain can be made to run
  against the blue cross edges.** See the
  [proof by contradiction](#directions-on-a-forced-half-graph).
* [`forcedExtremeAsymmetry`](ExtremeHalfGraph.lean) gives a second
  constraint in the original representation. There is a half-graph
  where one chain can be sampled [at an end](#asymmetric-contact-at-an-end)
  even after prescribing extra finite tests.
* [`catalogExtremeDirections`](ExtremeDirections.lean) puts the extreme
  chain and a reversed chain [in one half-graph](#keeping-the-extreme-and-reversed-directions-together)
  unless a label-preserving extension has a half-graph with a common
  red neighbour. [`catalogExtremeCases`](ExtremeCases.lean) gives a
  preliminary split when the two chains run in the same direction.
* [`representable_iff_orderedNonaligned`](OrderedNonaligned.lean)
  allows the half-graph to be indexed by **any prescribed linear
  order**, including the rationals, in a possibly larger representation.
  We may require the first chain to run against the blue cross edges.

* [`representable_iff_threeOrders`](ChainExtension.lean) gives an
  **equivalent representation problem**. Fix any linear order, for
  example the rationals. We may require three copies of that order,
  with blue within each copy and all red arrows cycling between copies.
  The proof may pass to a larger network.
* [`representable_iff_splitOrders`](OrderedSplitters.lean) adds
  **red two-step witnesses for every increasing pair** on all three
  orders. The witnesses for each part form an independent set and
  see each third point according to its position. In the case of three
  nonempty separator families, [SeparatorIteration.lean](SeparatorIteration.lean)
  forces a common orientation that persists through the next round.
* [`catalogDistinctChains`](InfiniteModel.lean) shows that **blue chains
  of length three alone fail uniform extension**. All three patterns
  (1,3,4), (3,1,4) and (3,4,1) occur, but some chain misses one of
  them. In fact [`intervalEdge`](IntervalContacts.lean) gives a red edge
  in a blue interval with endpoints in **any prescribed signed red
  neighbourhood**.
* [`catalogGapOrHalf`](GapOrHalf.lean) applies at **every point and
  either red sign**. Its two signed neighbourhoods contain an infinite
  half-graph of the prescribed sign, or the first contains a blue
  interval with a red edge joining the two neighbourhoods.
  Every red triangle has some vertex admitting this second possibility
  for at least one sign ([`IntervalEdge.someGap`](IntervalEdge.lean)).
  At a vertex with no gap in either order, [`catalogGapOrRectangle`](GapRoot.lean)
  extends **every prescribed red triangle** to two infinite chains.
  Each finite rectangle between the chains has infinitely many common
  cyclic completers blue to the original vertex.
  [`BoundaryTable.common`](BoundaryGap.lean) gives [arbitrarily many
  simultaneous roots](#reversing-arrows-at-a-root-without-gaps)
  for a single half-graph near such a vertex.
* [`catalogDistinctForks`](ForkUniformity.lean) proves a separate
  obstruction at every point x. Even within one signed neighbourhood
  of x, increasing pairs differ in their fourth-point extensions over x.
* [TwoPoint.lean](TwoPoint.lean) shows that transitivity on directed
  red edges forces **at most three colours on every blue past and future**
  and **at most five colours on the whole graph**. Thus in the six-colour
  case even the directed red edges split into distinct orbits
  (`catalogRedPairs`).
* [Building.lean](Building.lean) rules out **finite unions of relations
  with nested rows** for either blue direction, even on rows from a
  single signed red neighbourhood. This excludes finite vertex classes
  with blue determined by the classes and a comparison in a linear order
  chosen separately for each ordered pair of classes.
  [Generic.lean](Generic.lean) extends the obstruction to an auxiliary
  partial order that can vary freely on triples without reversing blue.
  [GenericOrders.md](GenericOrders.md) records separate informal
  restrictions on constructions from several generic linear orders.
  [GenericOrderCheck.md](GenericOrderCheck.md) and the [standalone verifier](generic_orders.cpp)
  exclude **any finite number of independent generic linear orders and any finite number
  of sorts**. This computer-assisted argument is separate from Lean.
* [`catalogHalfOrInfiniteLimits`](AscendingMiddles.lean) proves that
  **finitely many limiting red neighbourhoods force a red half-graph**.
  The proof ends in a [strict ascent in a finite blue order](#why-finitely-many-limits-force-a-half-graph).
  Without a half-graph, [`catalogHalfOrInfiniteColumns`](InfiniteColumns.lean)
  gives a blue chain xᵢ and disjoint infinite groups Yᵢ in a single
  signed red neighbourhood. Either each point of Yᵢ sees **only xᵢ**
  in red on the chain, or each sees **every xⱼ except xᵢ**.
  Each group converges to its own isolated limit.
* Still without a half-graph, take adjacent low and high limits.
  If one end cannot be prescribed as the centre of a return, the
  other gives a [nonisolated middle and an ordered array of exceptions](#choosing-the-centre-with-infinitely-many-limits).
  Each anchor has infinitely many return middles, all red to
  every other anchor ([`Accumulation.ordered`](OrderedExceptions.lean)).
* [`catalogEndStructure`](EndAlternatives.lean) proves that without
  a red half-graph **each end contains at least five distinct limiting
  red neighbourhoods, and at least one end contains infinitely many**.
  A [mixed diamond](#forcing-a-mixed-diamond) must occur. Some low
  and high limits are adjacent and have a common neighbour at each
  end. This uses a chain of five simultaneous red pairs. The
  [four-limit bound](#how-many-limits-must-occur-together-at-an-end)
  uses the diamond. The [fifth limit](#excluding-a-four-vertex-end)
  follows by analysing centres and their non-neighbours.
  The proof that [both ends cannot be finite](#what-finite-ends-force)
  excludes a [four-cycle](#excluding-the-four-cycle) and a
  [six-cycle](#excluding-the-six-cycle) of colours.
* [`endCases`](EndAlternatives.lean) splits the no-half-graph case
  further. Either a limit lacks one mixed direction, or the
  [colours on the two ends](#colouring-the-two-ends) have period
  four or six. In the six-cycle case every arrow between end limits
  advances by one modulo three. The split holds for infinite ends.
* Without a half-graph, [each end contains a red edge](EndEdges.lean)
  and the neighbourhoods of limits admit [minimal rows](StableRows.lean)
  even when both ends are infinite. See [edges and rows at infinite ends](#edges-and-rows-at-infinite-ends).
* Even with infinite ends, in any triangle with two low limits and
  one high limit, at least one of the lows can centre its edge to the
  high, provided there is no red half-graph. The reverse holds as well
  ([`centreOnTriangle`](PairedAnchors.lean)).
* Without a red half-graph, if two adjacent limits each occur at
  both ends, [five red graph colours suffice](SharedEnds.lean).
  This holds even with infinitely many end limits.
* In the **absence of a red half-graph**, three limiting red
  neighbourhoods cover the base, each contains a red edge and no
  point belongs to all three ([ReturnSupports.lean](ReturnSupports.lean)).
  Every limiting red neighbourhood is a finite union of finite
  intersections of ordinary red neighbourhoods. On a countable base
  there are [only countably many limits](PositiveLimits.lean).
  On **any** base every nonempty family of limits has a member
  [isolated by a finite sample](LimitIsolation.lean), and there are
  no infinite strictly increasing or decreasing sequences of limits.
* [`fiveOfSeparator`](CutFive.lean) proves that **five colours
  suffice for the entire red graph** whenever an independent set
  separates two nonempty sides with no forward blue edge from the
  upper side to the lower. The [five-colour argument](#five-colours-for-every-independent-separator)
  starts with [three colours for each side](TailBound.lean) and
  shows how to share colours across the cut.
* [`catalogSixPages`](SixPages.lean) therefore forces **a finite
  cover by cyclic completions** in the six-colour case. There is
  a finite list of red edges such that every point completes a
  red triangle on one of them. This requires [at least six
  edges](PageCount.lean) and forces [four limits of red
  neighbourhoods](PageGrid.lean) with prescribed intersections
  and a [binary tree of limits](PageIteration.lean).
  [`matchingsOfSix`](MiddleMatching.lean) gives three pages with
  distinct tails and distinct heads persisting at each blue end.
  For each red direction between the ends, two pages with distinct
  tails and distinct heads recur at the [middle of a return](#covering-the-middle-of-a-return).
* [`blueDiameter`](BlueDiameter.lean) shows that in a six-colour
  representation, **forward blue paths alone** connect all remaining
  points after deleting any independent set. A single length bound
  works for all such deletions in that representation. For any
  finite sample we can [confine the paths to a single finite
  enlargement](BlueTest.lean).
* [`Frame.noUniversal`](UniversalLimit.lean) rules out **every lower
  point red to the entire upper side**. Each lower point has a blue
  successor in the upper side and each upper point has a blue
  predecessor in the lower side.
* [`twoEnds`](TwoEnds.lean) shows that **deleting any block leaves
  at most two strong components** when paths can follow red edges in
  either direction and blue edges forward. Both components are infinite
  when there are two. [`catalogBlockDiameter`](BlockDiameter.lean)
  gives a **uniform bound on every finite distance**, independent of
  the representation and the deleted block. This is an existence
  result without a numerical estimate.
* If **any directed odd red cycle survives** a block deletion, the
  remaining graph is strongly connected
  ([`outsideOddPeriod`](CutSides.lean)), extending the
  [triangle case](CutTriangles.lean).
  This also holds for every block if the original red graph requires
  six colours, by [`sixConnected`](CutPalette.lean).
  For each of the three blocks of a separated cover,
  [WallPaths.lean](WallPaths.lean) gives paths of
  length at most five between every pair of remaining points, even
  after further finite deletion. A bound of seven holds for deletion
  of [a red neighbourhood](NeighbourPaths.lean) or
  [an independent set](IndependentPaths.lean) with finite exceptions.
  Every block whose deletion disconnects the graph must have
  [infinite internal red degree at every point](CutRoles.lean).
* [`catalogSharedPaths`](Midpoints.lean) gives two neighbours of
  either prescribed red sign at **every vertex** with infinitely many
  shared blue midpoints back to that vertex, in either chosen direction.
* [`catalogForcedNesting`](ForcedNesting.lean) forces **nested common
  red neighbourhoods** in every nonempty saturated network. In the
  original network this gives complete red tripartite graphs with
  any two finite part sizes and an infinite third part.
* [`catalogLocalTriangles`](LocalSplitters.lean) gives three infinite
  parts already in the original network if there is no half-graph,
  together with restrictions on the witnesses that distinguish pairs
  in each part.
* `catalogNoAbelian` excludes translation-invariant representations on
  **every abelian group**, finite or infinite.
  [`catalogNoFCGroup`](FCGroup.lean) excludes representations invariant
  under both left and right translations on **any group with finite
  conjugacy classes**. On any group, invariance under both actions
  [forces a red half-graph](BlockTest.lean).
* `catalogInfinite` excludes a nonempty finite saturated network.
* `catalogUnboundedMinimum` gives a red triangle with **at least n
  alternative completions on each edge**, for every n. Thus no fixed
  bound on the least number of completions per triangle can work.
* `catalogJointAlternatives` gives infinitely many possible first vertices.
  Choose any finite selection of them and any n. For each selected x
  we can choose a red neighbour y and n alternatives on each of xz and
  yz. The **same infinite set** of third vertices z then works for all
  the choices. Different x may use the same y.
* `catalogInfiniteAlternatives` strengthens this in the absence of a red
  half-graph. Each y can then be fixed before the finite selection, and
  the sets of alternatives on xz and yz can both be infinite.
* [`catalogPairChains`](ThinHalf.lean) forces a **red half-graph or a
  cyclic red complete tripartite graph** with a blue pair and two
  infinite blue chains. In the latter case both points of the pair
  send arrows to every point of the first chain, which sends arrows
  to the whole second chain, which sends arrows back to both points.
* `catalogRootDiagrams` gives **infinitely many roots** in one rich set A.
  Inside the red neighbourhood of each root there is an infinite
  complete bipartite graph or a half-graph. In the latter case one chain
  lies inside A and the other can be required to see any prescribed
  finite sample of A in red.
* `catalogLocalAlternatives` shows what must happen if infinite simultaneous
  alternatives fail. Either a half-graph persists at a fixed root as above,
  or there are two half-graphs sharing a chain, with all cross edges
  between the two other chains red. In the second case the whole diagram
  can avoid any prescribed finite set.
* `catalogAbundant` fixes a red edge xy and a point v distinct from x.
  For every n one can choose n points other than y, then find infinitely
  many cyclic completers z of xy such that **all n points complete xz**
  and **v completes yz**. In particular, `catalogNotPrivate` rules out
  the hypothesis that every red triangle has some edge with just one
  completion.
* `catalogSimultaneousBooks` gives either a red half-graph or an infinite
  induced red matching and an infinite blue chain whose members each
  complete every matching edge. In the second case the entire diagram
  can avoid any prescribed finite set.
* `catalogDominating` gives infinitely many pairwise disjoint finite sets.
  Each set contains a red neighbour of every point, including every
  member of the set. The red direction can depend on the point.
* `catalogInfiniteBiclique` gives two disjoint infinite sets S and T
  with every edge between them red. Both sets are fixed simultaneously.
  The directions of the red edges may vary.
* `catalogDirections` chooses both sets as blue chains. The red edges
  between them either all point the same way or encode the order on ℕ.
* `catalogSplitTest` enlarges any finite sample F to a finite test G.
  For every return over G and every x in F, the incoming red neighbours
  of x in G occupy at least two of the three classes determined by w.
  The same holds for the outgoing red neighbours.
* [`noOffFinite`](CofiniteFour.lean) proves that **the red graph
  still requires at least four colours after any finite deletion**.
  For every n, [`catalogEveryRobustFour`](EveryFour.lean) gives a finite
  sample that works simultaneously for all deletions of at most n
  vertices. Six colours suffice on the entire graph, since the three
  blocks of a limiting return each split into two independent sets.
* [`catalogInfiniteFourPairMatching`](EveryFour.lean) forces an
  **infinite red matching between every pair of colours** in every
  proper four-colouring. Even if the colouring is proper only outside
  a finite set, [`OffFour.hub`](CofiniteHub.lean) gives one colour
  with arrows in both directions to each of the other three,
  persisting beyond every finite sample.
* `deleteSign` shows that deleting a point and all its red neighbours of
  either one sign still leaves a graph requiring at least three colours.
* `catalogDisjointBooks` gives an infinite sequence of **pairwise vertex-disjoint**
  directed red edges, avoiding any prescribed finite set. Every finite selection
  has infinitely many common cyclic completers in the original network.
  For an edge `x → y`, a completer is a point `w` with `y → w → x`.
* `catalogManyCentres` gives infinitely many points of **infinite red
  degree in the same rich set**. Any finite selection of edges from
  these stars has infinitely many common cyclic completers. The completers may depend
  on the selection. `catalogInfiniteFan` states the one-centre result with
  one fixed red direction.
* `fanOrGridTest` gives one finite test for any m and n. Every return over
  the test has either a middle point completing a star with n edges or
  a low point completing a red complete bipartite graph with parts of
  sizes m and n. The second alternative also requires nesting.
* `catalogBooks` gives a family of distinct edges with this common completion
  property. Its proof allows shared endpoints.
* `anchoredBooks` also controls where the completers occur. Given any root and
  any two prescribed red directions, one can choose the infinite family so
  that the following holds for every finite selection and every finite test
  set F. A common completer w outside F lies on a path `h < w < l`. The edges
  from the root to l and from l to h have the prescribed red directions.
  Every point of F is above l or red to l, and below h or red to h.
* `finiteTest` reverses the choice of the test set. For every n there is one
  finite F such that **every** such return over F, with either red direction
  between l and h, completes at least n distinct directed red edges of F.
* `twoPagesTest` forces **two disjoint edges completed by w itself**
  on a single finite test, independently of the choice of return.
* `matchingTest` also gives a single test F for all returns. Given n and
  a finite set E to avoid, one of l, h or w completes n pairwise disjoint
  edges in F outside E. Those same n edges have infinitely many common
  completers. The choice among l, h and w may depend on the return.

## Why every representation contains a half-graph

The conclusion concerns actual points of the original network.
There are two sequences x and y and labels a and b such that

| Entry | Label |
| --- | --- |
| xᵢ to yⱼ for i ≤ j | the same red a |
| xᵢ to yⱼ for j < i | the same blue b |
| xᵢ to xⱼ for i < j | a fixed blue direction |
| yᵢ to yⱼ for i < j | a fixed blue direction |

The two directions within the chains can differ. The proof of
[`forcedHalfGraph`](ForcedHalfGraph.lean) assumes this conclusion
fails. It uses three consequences proved earlier in the development.

* The graph of limiting red neighbourhoods has symmetric adjacency.
  [Some low and high limits are adjacent](MixedDiamond.lean).
* On any such edge at least one endpoint can centre a sampled
  return ([`oneCentre`](PairedAnchors.lean)). The return supplies
  a middle and a cover of the base by the centre, leaf and middle.
* [Restricted neighbourhoods](StableRows.lean) admit inclusion-maximal
  members even for infinite sets of rows and columns. Apply
  `minimalRowOn` to the sets of missing entries.

### A centre can use only one mixed sign

Suppose I centres two returns with leaves J,H and middles A,B
respectively. Take I low, so the leaves are high. Then **I,H,A
also cover the base**. Otherwise take y outside all three and
a sufficiently high representative h of H with y < h. The two
middles miss one another and each misses both leaves. Interpolate
a representative p of B above h, then a representative q of A
with p < q < y. We can require h and q to be blue comparable.
This gives h < q and a forbidden blue triangle with y.

If J and H were adjacent, the triangle on I,J,H would force
opposite internal directions at I in A, using the covers I,J,A
and I,H,A. Thus J and H miss each other. By the mixed link rule
the two edges at I have the same sign
([`Mid.independentLeaves`](CentreSign.lean)).

Orient red so a chosen centred edge points from its centre to its
leaf. There is an incoming edge to the centre from the other end,
by the triangle at a centre. The preceding comparison forces that
edge to be centred at its source too. We can now extend backwards
as often as needed. The same argument applies to *every* mixed
incoming edge at a vertex that centres an outgoing edge.

### Four returns and a shortcut

Take four alternating edges A → B → C → D → E, each centred at
its source. Write W,U,V,T for the respective middles. We show that
**W sees D and A misses E** ([`CentredArc.four`](FourReturns.lean)).
Read blue so D is low. The mixed chords give C → A, D → B and E → C.
Successive middles are adjacent by the covers. Whenever their edge
lies on a triangle, [its direction follows the path](CentreSign.lean)
by opposition of internal signs.

Take representatives t,d of T,D which miss each other and complete
a red path t → z → d. Passing to a limit Z of these bends preserves
the internal directions at every common neighbour of either pair
([`Mid.returnBend`](ReturnBend.lean)). The internal direction at D
in T excludes Z from T and opposition excludes it from D. Thus Z
sees E. The sign at E then makes Z miss C, so Z sees V by the
third cover.

If Z missed B it would see U. The triangle U,V,Z would give U → V
and hence Z → U. This contradicts the internal sign at Z in V
from t → z. Thus Z sees B. No limit can see T,Z,D together, since
a block cannot contain a directed red path of length two. So B
misses T. Also C misses T by the last return. Hence T sees U.
If W saw T, the triangles on W,U,T and U,V,T would force opposite
directions on UT. Thus W misses T.

Now take representatives b,z of B,Z. Sample w of W with w < b
and then t of T with b < t < z. The nonedge WT allows w < t.
If W missed D this would violate the last return's order, so W
sees D. Also A sees T, since otherwise the first return could
interpolate another w with t < w < b. The chord D → B and the
first cover force an internal direction at D in W incompatible
with Z seeing W. Thus Z misses W. If A missed Z, the first
return's order would forbid t < z. So A sees Z. Finally an edge
AE would force an internal direction at A in T, by C → A and
the last cover, opposed to that at T in A from t → z. This proves
the two claims.

Add a fifth centred edge E → F. The four-step result from B gives
U adjacent to E and B missing F. Also C misses F by the common
target D. Thus F sees U. If F missed A, it would see W too.
The triangle W,U,F forces U → F, impossible in the triangle
with E → F. Consequently A sees F, and since B misses F the sign
is A → F ([`CentredArc.shortcut`](FourReturns.lean)).

### A strictly larger row

Fix a vertex J centring a mixed outgoing edge. Among its mixed
predecessors E maximize the row of contacts to vertices F at J's
end which miss J and centre a mixed outgoing edge. The edge E → J
is centred at E. Extend backwards to A → B → C → D → E → J.

The shortcut gives A → J. For every F in the row of E, the edge
is E → F since F misses J, and is centred at E since F centres an
outgoing edge. The shortcut again gives A → F. But B is a test
vertex, since it misses J by the four-step result and centres BC.
It sees A and misses E, as B and E both point to C. This contradicts
maximality ([`CentredArc.impossible`](ForcedHalfGraph.lean)).
It excludes the entire case without a red half-graph, independently
of the earlier counts and colourings of the ends.

### Prescribing the order of the half-graph

[`HalfGraph.uniform`](OrderedHalfGraph.lean) thins both sequences
by the same increasing map so that they avoid any specified finite
set and each old point in that set sees a constant label along
each sequence. For a finite subset of any linear order, place its
elements at their ranks on the thinned sequences. The ultrapower
over pairs of finite sets preserves every old label and realizes
the entire prescribed order with both chains uniform over the
original base. This gives [`representable_iff_orderedHalfGraph`](OrderedHalfGraph.lean).
Only this change of index order may require enlarging the base.

## Directions on a forced half-graph

Call a half-graph **aligned** if both blue chain labels equal the
blue cross label b. The two internal labels are part of the data in
[OrderedHalfGraph.lean](OrderedHalfGraph.lean). The theorem
[`forcedNonaligned`](ForcedNonaligned.lean) rules out the hypothesis
that every half-graph in the given representation is aligned.
It leaves open which of two patterns can occur in a representation
of the algebra.

| Pattern | xᵢ to xⱼ for i < j | yᵢ to yⱼ for i < j | xⱼ to yᵢ for i < j |
| --- | --- | --- | --- |
| Mixed | 7 − b | b | b |
| Both reversed | 7 − b | 7 − b | b |

Here the first chain is chosen to run against b. If only the
second chain does so, [extend the half-graph](OrderedHalfGraph.lean)
to the reverse of the desired order. Then interchange the chains
and read the indices backwards. This reverses the red and blue
cross labels and exchanges and reverses the chain labels. The
[extension](OrderedNonaligned.lean) preserves all labels between
old points. Each old point sees a constant label on each new chain.

The earlier [case split](HalfGraphCases.lean) records two consequences
of full alignment. The argument below uses the centred return.
The separate calculation with diagonal midpoints also yields
information for mixed chains.

### Asymmetric contact at an end

Given a finite set of old points, a sample of a limiting red
neighbourhood A is a fresh point whose red neighbours in the test
set are exactly its members in A. Extreme samples also agree on
the label from every old point in the test set outside A. Call
that fixed blue label b. A limit that admits such samples for
every finite test is an end.

[`forcedExtremeAsymmetry`](ExtremeHalfGraph.lean) gives limits A,B
with the following properties in every nonempty representation.

* A can be sampled inside B.
* B can be sampled outside A.
* At least one of these two choices can always be made with extreme
  samples of a fixed blue direction b.

Choose those limits first. We may then specify any function
enlarging each finite test set, for instance by adding witnesses
to paths between its points. Alternating the samples and thinning
gives a half-graph x,y. Each later pair still knows the red
neighbourhoods on the enlarged tests covering both earlier chains
([`ExtremeAsymmetry.realize`](ExtremeHalfGraph.lean)). For any
countable list of old points, the i-th pair can be required to pass
the tests on the first i points ([`sequence`](ExtremeHalfGraph.lean)).

If x is extreme then each late xᵢ sees an earlier yⱼ with label
7 − b, opposite to the label within x. If y is extreme then its
chain direction is b, but this alone does not determine the blue
cross label. A further argument combines the two conclusions
under a hypothesis about common red neighbours.

### Keeping the extreme and reversed directions together

A **root** is a single point red to every member of both chains.
[RootExtension.lean](RootExtension.lean) allows the root and chains
to live in an extension that preserves all old labels. In particular
a half-graph lying in a single limiting neighbourhood has a root in
an ultrapower. If the two limits A and B of an asymmetric pair
already share an old point, testing it throughout the construction
gives a root in the original representation.

Assume there is no such rooted extension. Then the two constraints
above hold **on the same half-graph**, by
[`catalogExtremeDirections`](ExtremeDirections.lean) and
`DirectedAsymmetry.realize`. We still choose the supports and the
extreme side before specifying the extra finite tests. If mixed
chains are also excluded, [`catalogExtremeReversed`](ExtremeReversed.lean)
gives both internal labels b and late cross label 7 − b, with one
chain extreme in direction b.

The first step is [`forcedLater`](ForcedLater.lean). We can always
find A sampled in B with **extreme** B samples outside A. Suppose
otherwise. Whenever P can be sampled inside Q, a finite test forces
extreme Q samples into P. This implication suffices for the centred
return proof below. At the steps that need the other implication
there are two ways to recover it locally.

* A shared old point suffices, as above.
* If P,Q,R cover the base and extreme P samples must be in both
  Q and R, any asymmetric contact starting at those samples would
  give a half-graph inside Q or R. Indeed the second sample misses
  P and must hit at least one of the other two supports arbitrarily
  often. See [`reflectsOfCover`](LocalContact.lean).

To start that proof, the earlier extreme alternative must hold.
Keep its first sample while making two returns with opposite red
signs ([PreserveReturn.lean](PreserveReturn.lean)). If both opposite
ends miss the first support, the return covers force the first
sample into both middle supports. The second sample of the asymmetric
pair must avoid both of these or give a rooted extension. So it hits
both opposite ends. The assumed implication puts both opposite
samples in the second support, which would then contain a directed
red path of length two. Thus some opposite end has reciprocal contact
([EndAlternation.lean](EndAlternation.lean)), enough to start the
centred return argument. This proves the first step.

For the second step fix a limiting column f for the A samples in B.
On any finite test we may demand all labels from old points t to
the new x equal f(t). We may also fix f(x) to be the internal
direction of the x chain. Write < for direction b of the extreme
B samples y. If both chains increase and the late blue cross edges
also point forward, we can choose y outside A with f(y) = 7 − b.
Take x first, y extreme over x, and then y < w < x. A later column
sample x′ gives w < x < x′ < y < w, forcing w red to x′. Hence w
belongs to A and misses B. Every earlier y₀ outside B with
f(y₀) = 7 − b satisfies y₀ < y < w < x < y₀, forcing y₀ red to w.
Taking a limit W of the w gives extreme B samples in W and W samples
outside B. The new **first** chain is extreme, so its direction
is reversed relative to the late cross label. This is
[`FirstColumn.rotate`](ExtremeColumn.lean).

### Rooted or mixed half-graphs

A **root** is one point red to every point on both chains. A **mixed**
half-graph has opposite internal blue directions. The intermediate result
[`rootOrEndPattern`](RootOrMixed.lean) gives three possibilities for
any nonempty representation. They need not be exclusive.

1. A label-preserving extension has a rooted half-graph.
2. Two opposite ends have asymmetric contact. A low sample can
   lie in the high support while a high sample lies outside the
   low support.
3. There is a return between opposite ends with forced contact in
   both directions. Each end can be sampled outside the middle
   support. These two choices can be made independently.

The precise predicates are in [EndPattern.lean](EndPattern.lean).
[`manyOrEndPattern`](RootOrMixed.lean) strengthens the first alternative
to arbitrarily many distinct roots on a single infinite half-graph
for each requested number. We first describe the one-root version.
Assume the first possibility fails. Then the other two give the
following tables in the **original** representation, with the blue
direction chosen so the second chain increases. In both tables
xᵢ → yⱼ for i ≤ j, after choosing the red direction.

| Source | x chain | y chain | For i < j | Extreme chains |
| --- | --- | --- | --- | --- |
| Asymmetric ends | decreasing | increasing | xⱼ < yᵢ | both |
| Both ends can miss the middle | decreasing | increasing | yᵢ < xⱼ | y |

In the last row x samples the middle support and y samples an
endpoint. The middle cannot be sampled inside both ends. Otherwise
the middle and one end would have asymmetric contact with the other
end as a common successor. So one of the two exclusive parts supplies
the middle samples, and the order on the exclusive parts fixes the
late cross label. The supports are disjoint in both rows. A shared
point would be a root. [ExtremeMixed.lean](ExtremeMixed.lean) fixes
the supports and the blue directions *before* any finite tests are
added, including tests chosen as a function of the previous points.

In an extension one may prescribe the entire index order, keeping a
root in the rooted case. In the mixed case one can also normalize
the late label by reversing the index order and exchanging the two
chains ([OrderedRootOrMixed.lean](OrderedRootOrMixed.lean)).

For the stronger alternative the supports of an asymmetric pair
may share finitely many points. A shared point used to force reverse
contact in the one-root proof must now occur outside any prescribed
finite set ([`SharedOften`](ManyRoots.lean)). A fresh sample escapes
every finite set, so such samples still supply this test. Likewise,
if both samples hit a third limit, one can take arbitrarily many
distinct realizations of the limit on their common tests
([`manySuccessors`](ManyRoots.lean)). These changes allow the same
argument with centred returns to prove the stronger split.

#### Starting a centred return

Suppose all three possibilities fail. The following two tests for a
rooted half-graph recur throughout the proof. If samples of A lie
in B and samples of B avoid A, a point in A and B roots the resulting
half-graph. If those samples on both sides also belong to a third
limit H, a point realizing H in an ultrapower serves as root
([`commonSuccessor`](RootExtension.lean)).

Failing the second possibility, a single extreme contact between
opposite ends forces every sufficiently good extreme sample on
each side into the opposite support. Here is why such an edge
exists ([LocalChain.lean](LocalChain.lean)).

* Suppose extreme A samples can lie in Q while Q samples miss A.
  At one such sample x take two simultaneous returns, with x → h
  and j → x. Call the other ends H,J and the middles C,D.
  If both opposite pairs miss, x,h belong to C and x,j belong
  to D by the covers. Then h misses D and j misses C, since no
  support contains a directed red path of length two. Thus h
  belongs to J and j to H. Meanwhile Q samples missing A must
  miss C and D by the common successor test, so they lie in
  H and J. The same test forces h and j into Q. This puts
  j → x → h inside Q ([EndAlternation.lean](EndAlternation.lean)).
* Otherwise every contact from an extreme sample forces the
  reverse ordinary contact. A shared point gives the remaining
  reverse test. If opposite ends missed one another, this would
  give [`SeparatedEnds`](SeparatedEnds.lean), excluded by the
  [five-return argument](#five-successive-returns).

Complete the edge by a return. Failing the third possibility, one
endpoint is forced into the middle. It is the **centre**. The other
endpoint and the middle cannot have contact even on ordinary
samples ([ExtremeCentre.lean](ExtremeCentre.lean)). A centre reflects
any outgoing extreme contact into a reverse ordinary test, by the
two root tests and its cover. This fact is local to the centre.

#### Five centred returns

A centred edge can be extended backwards. The two outer ends
of this turn meet in both directions. The new edge must be centred
at the new end because two leaves of a single centre are independent
([LocalBefore.lean](LocalBefore.lean)). A point shared by the
supports of a centred edge fixes its sign on independent samples.
Changing the leaf to a nonadjacent one preserves the sign
([SingleLocal.lean](SingleLocal.lean), [LocalSign.lean](LocalSign.lean)).
This gives predecessors with the same sign and forces a red chord at
each turn ([LocalMotion.lean](LocalMotion.lean)).

Take A → B → C → D → E → F with middle supports P,Q,R,T,V.
The chords run C → A, D → B, E → C and F → D. For the middle
supports use markers, sampled together with their centres.
The label [P,Q] samples P first and Q independently afterwards
using two successive ultrafilter limits. Its being red says that
P samples lie in Q. One must justify any reversal of sampling order.
[OrderedSamples.lean](OrderedSamples.lean) distinguishes these labels
from simultaneous labels. [LocalMarkers.lean](LocalMarkers.lean)
proves the reverse contact for a marker hitting a reflecting end of
the same blue direction.

* Adjacent middles meet both ways. For the reverse implication,
  if Q missed P, then sampling P,C,Q,P in order gives three blue
  steps against the internal direction of P. The C,P diagonal
  is blue, forcing a forbidden blue triangle. A red path from
  the R marker to its simultaneous centre excludes R hitting A.
  Thus P,Q,R form a red triangle, as do Q,R,T
  ([OrderedThree.lean](OrderedThree.lean)).
* If their signs ran backwards, another path from a Q marker to
  its centre would give a blue cycle through T and P. Hence
  P → Q → R → T ([OrderedSigns.lean](OrderedSigns.lean)).
* The first four returns force P to hit D and A to miss E.
  Failure of the first assertion gives a blue cycle through B,P,T.
  For the second, suppose A hits E. The covers fix the red signs
  from D to P,T and from A to T. On a simultaneous path t → z → d
  from a T marker to its centre, z must miss A,P,D,T. Sampling
  z,T,P now gives a blue cycle ([OrderedFour.lean](OrderedFour.lean)).
* Shift the four-return result one step. Q hits E and B misses F.
  If A missed F, then F would hit P and Q by the covers. This
  makes [F,Q] and [F,E] identical red labels although E hits Q.
  Thus A hits F ([OrderedShortcut.lean](OrderedShortcut.lean)).
  The sign is A → F since B misses F.

Finally fix J → K. Choose a predecessor E maximizing, by inclusion,
its extreme contacts with centres of the opposite direction which
miss J and have an outgoing edge of the given sign. The eligible
predecessors are the ends of the required direction hitting both
J and K. Positive contacts survive taking limits along an inclusion
chain ([LocalMaximum.lean](LocalMaximum.lean)). Prepend four times
to get A → B → C → D → E → J. The shortcut A → J puts A among
the eligible predecessors. For each counted contact E,F the sign
is E → F since F misses J. The same shortcut with F in place of J
shows that A retains this contact. But B misses J, A hits B and
E misses B. This strictly enlarges the supposedly maximal set,
a contradiction ([RootOrMixed.lean](RootOrMixed.lean)).

### Forcing a common root

In [ForcedRoot.lean](ForcedRoot.lean), the two sources of mixed
half-graphs above each lead to a contradiction **if there is no
rooted half-graph in an extension**. The extension in
[RootExtension.lean](RootExtension.lean) must preserve all labels on
old points and must realize only finite label matrices already present
in the old representation. These requirements hold for ultrapowers
and are closed under composition ([FiniteCopies.lean](FiniteCopies.lean)).
For a finite set of germs one can choose a single coordinate at which
all labels are correct, including zero for equality.

Consequently [OrderedRoot.lean](OrderedRoot.lean) gives the following
pattern in the original representation, for every finite size n.
There are two blue chains and a point p, with

* p → xᵢ and yᵢ → p for every i,
* xᵢ → yⱼ for i ≤ j,
* xᵢ < yⱼ for j < i.

Here each arrow colour may be reversed throughout. The two chain
directions and both cross labels are fixed independently of n.
For an infinite index order, one can realize the entire pattern in
an extension, with each chain uniform over the old points. A proof
that all such rooted diagrams are impossible for some chosen
infinite order would therefore prove nonrepresentability.

#### Ordered tests for a root

Write S R T when the iterated label on samples sᵢ,tⱼ, taking i
before j, is red. The labels are chosen by successive ultrafilter
limits, with i outermost. This convention applies even to auxiliary
samples that may repeat. If S R T and T misses S, any common
red neighbour on the two large sets of samples gives a root.
Indeed neither sample can concentrate at a single point, since
that would make the two red tests agree. The asymmetric support
argument now applies ([VariableRoot.lean](VariableRoot.lean)).
A common earlier sample gives an actual root by fixing that sample.
A common later sample gives a root in an ultrapower by holding its
germ fixed ([VariableExtension.lean](VariableExtension.lean)).

#### Opposite ends

For the one-root obstruction first exclude a cyclic configuration of three chains. With R
denoting either red label, suppose that for i < j,

    xᵢ R yⱼ,   yᵢ R mⱼ,   mᵢ R xⱼ,
    xⱼ < yᵢ,   mᵢ < yⱼ,   mⱼ < xᵢ,   yᵢ < yⱼ.

The x direction is immaterial. Hold a later y fixed as a point
z in an ultrapower. For each i, complete the blue cycle

    mᵢ < z < wᵢ < vᵢ < mᵢ

with the red sign mᵢ → wᵢ chosen to agree with mᵢ → yₕ for h < i.
In particular wᵢ misses yₕ. Take g < h < i < k < r with all the
ordered tests simultaneous ([CutTests.lean](CutTests.lean)).
Each of wᵢ,vᵢ can hit at most one of the three earlier roles and at
most one of the three later roles, by the root tests.

* If m decreases, vᵢ hits mₕ or yₕ, since missing both would give
  vᵢ < m_g < yₕ < vᵢ. Hence vᵢ misses xₕ. Then wᵢ hits xₕ or
  xₕ < y_g < wᵢ < vᵢ would give xₕ < vᵢ < mᵢ < xₕ.
  Thus wᵢ misses mₕ and mₕ < wᵢ, so the square forces vᵢ red to
  mₕ. This makes vᵢ miss y_g and again gives xₕ < vᵢ.
* If m increases, yₖ and mᵣ both lie between mᵢ and z, so each
  hits wᵢ or vᵢ. The two witnesses therefore miss xₖ.
  Now xₖ < yₕ < wᵢ gives xₖ < vᵢ, forcing vᵢ red to mᵣ.
  Thus wᵢ hits yₖ. If vᵢ hit xₕ, the fixed z would root x and v.
  If wᵢ hit xₕ, an earlier x would root w and y. Missing both
  gives xₕ < y_g < wᵢ < vᵢ and the same contradiction as before.

See [CutOrder.lean](CutOrder.lean) and [StrictCycle.lean](StrictCycle.lean).
All the inequalities use blue steps only after excluding a red diagonal.

Now sample low x and high y at the asymmetric ends, with x in the
support Y and y outside X. Sample y after testing x, and take
y < m < x. The square on two successive samples forces Y R M.
Then X misses M, since otherwise X and Y have a common successor.
If M hits X, it misses Y and the prohibited cyclic configuration
appears. Hence M hits Y by the cover.

[ReciprocalEnd.lean](ReciprocalEnd.lean) constructs a second low
sample p with y → p in the sign Y → M. It can be chosen in X
outside Y and M by the order on the exclusive parts of the cover.
Take y < u < p. Two further applications of the cyclic obstruction
force Y,M,U to be mutually red, directed Y → M → U → Y.
Choose u → t → y. Red triangles force t to miss Y,M,U. By the two
covers, t belongs to X and P. Since P hits X, a common support point
forces X to hit P as well. Now X must hit the samples t by the
common successor test at P. But xᵢ and tⱼ point to yⱼ in the same
red direction for i < j, a contradiction.

#### Arbitrarily many simultaneous roots

The actual proof of [`forcedManyRoots`](ForcedRoot.lean) assumes a
bound on the number of roots of any one infinite half-graph in
extensions preserving finite copies. It uses the stronger split
above. In the ordered tests for a root, the common neighbour must
now vary independently of the two chains. [ManyVariable.lean](ManyVariable.lean)
handles both orders of sampling.

For opposite ends, [ManyCycle.lean](ManyCycle.lean) revisits the
cyclic table with x low and y high. A low sample lies below each
earlier tested point that it misses, and a high sample lies above
each such point. In the decreasing case m is also low. Take w high
with the required red sign at m, then w < v < m. Both witnesses
are fresh and the decreasing argument above applies.

In the increasing case write yᵢ → mⱼ for i < j. In the following
comparisons all distinct indices are sampled in increasing order.
A useful obstruction is a pair yⱼ < qⱼ < vⱼ where qⱼ hits earlier
m and vⱼ lies below earlier x. Indeed q is fresh by the high test.
It must miss earlier x and y, since hitting either would give
arbitrarily many common roots. Then for h < i < j, blue steps give
yₕ < qⱼ and xᵢ < qⱼ, contradicting qⱼ < vⱼ < xᵢ.

* Choose a low pⱼ with yⱼ → pⱼ and yⱼ < lⱼ < pⱼ. If pⱼ misses
  earlier mᵢ then pⱼ < mᵢ < yⱼ forces lⱼ red to mᵢ. The fresh l
  must miss earlier x,y. Thus yᵢ < lⱼ, forcing pⱼ red to yᵢ by
  the low test. Now p must miss earlier x, giving the obstruction
  with q = l and v = p. Hence mᵢ hits pⱼ.
* The common sign from yⱼ makes pⱼ miss later mₜ. The asymmetric
  pair m,p cannot have later x as common roots. Thus pⱼ misses
  later xₖ and mₜ < xₖ < pⱼ gives mₜ < pⱼ for j < k < t.
* Fix an early i and choose yⱼ → vⱼ with vⱼ < mᵢ. Take
  yⱼ < qⱼ < vⱼ. Again vⱼ misses later mₜ and vⱼ < mᵢ < mₜ
  gives vⱼ < mₜ. Thus vⱼ hits later pₛ, since otherwise
  pₛ < vⱼ < mₜ < pₛ for j < s < t. In particular v is fresh,
  since a constant v would miss pₛ by the common sign from yₛ.
* Now vⱼ misses mₖ for i < k < j, since later p would supply
  common roots for m,v. Both mₖ and yₖ lie between mᵢ and yⱼ,
  so each hits at least one of qⱼ,vⱼ. Thus qⱼ hits mₖ and
  must miss yₖ. Hence vⱼ hits yₖ and misses xₖ. This gives
  vⱼ < mₜ < xₖ and hence vⱼ < xₖ, the obstruction above.

[ManyReciprocal.lean](ManyReciprocal.lean) then repeats the second
low sample argument. At each high sample separately, test the
second low sample against an outside point of the same red sign.
This forces the required order without fixing a common neighbour.
The final path witness t is fresh since it hits its simultaneous
y and misses later y. Thus all uses of shared points in the
contradiction allow arbitrarily many choices.

#### When both ends can miss the middle

[MissedTable.lean](MissedTable.lean) samples low x and high y
independently outside the middle support. Here m samples the
middle and the ends are named so that m lies in Y alone.
For i < j the required comparisons include

    xᵢ R yⱼ,   mᵢ R yⱼ,   yᵢ → xⱼ,
    yᵢ < mⱼ < xᵢ,   xⱼ < mᵢ.

The x and m chains decrease and y increases. For each pair i < j
choose six witnesses as in [MissedPalette.lean](MissedPalette.lean),

    q → yⱼ → r,    q < yᵢ,    r < yᵢ,
    yⱼ < v < q,    yⱼ < u < r,
    q → B → yᵢ,    yᵢ < c < B.

Low and high tests constrain these witnesses against all later x,y.
Take four ordered indices. Each edge colour depends only on the roles
and the relative positions of the indices actually used. This follows
by deleting unused ultrafilter limits ([FourLimit.lean](FourLimit.lean)).

A simultaneous root test uses two chain roles A,C varying at
positions i,j and a root role T varying at a separate position k.
A fourth position may occur as a fixed parameter. Suppose Aᵢ hits
Cⱼ and Aⱼ misses Cᵢ, while Tₖ hits both Aᵢ and Cᵢ. Then the label
between two copies of T varying only at k must be zero. Otherwise
one can take as many distinct copies as desired while preserving
the comparisons with both chains. [FourMany.lean](FourMany.lean)
checks the six possible orders of the varying chain position, the
root position and the parameter. Earlier choices can be made in
finite batches, and later choices held fixed in ultrapowers
([ManyLimit.lean](ManyLimit.lean)).

The finite contradiction uses 179 edge variables, 33 initial
constraints, 408 triangle tests and 70 simultaneous root tests.
Colour 0 allows coincident witnesses. [MissedRealize.lean](MissedRealize.lean)
derives every test from the samples. [MissedConflict.lean](MissedConflict.lean)
then narrows the domains of the edges and splits on a remaining edge
at 25 nodes. The [generator](generate_missed.py) emits Lean proofs
using [ColourDomains.lean](ColourDomains.lean) and
[JointDomain.lean](JointDomain.lean). Running the generator is
optional. The build checks the proof without invoking Python or
a SAT solver.

#### Transferring the three chains

All roots belong to one signed red neighbourhood of x₀. Blue orders
that neighbourhood, so [JointRoots.lean](JointRoots.lean) sorts the
roots by their finite ranks. Transfer the roots and a finite prefix
of both chains back to the original network using finite copies.
[JointOrders.lean](JointOrders.lean) fixes the four labels on an
unbounded set of sizes, then restricts to get every size. In an
ultrapower over finite subsets of a prescribed order, use the rank
of each index in the finite test on all three chains. This realizes
the full order in one extension preserving finite copies.

#### Gaps in blue intervals

A red neighbour y of p gives a [gap](RootSwitch.lean) if, among
the neighbours of p of the opposite red sign, there are u < t < v
with u < y < v but y red to t. For a rooted half-graph indexed by
the natural numbers, opposite chain directions force infinitely
many gaps at the root ([RootMixedGap.lean](RootMixedGap.lean)).
If the root has only finitely many gaps, discard a fixed prefix.
Every finite selection from the remaining pairs then has infinitely
many simultaneous roots blue to the original root
([RootPages.lean](RootPages.lean)).

In a red triangle whose vertices all have only finitely many gaps,
at least one vertex gives a gap at another
([RootTriangle.lean](RootTriangle.lean)). Applying this to large
complete cyclic tripartite graphs gives [`manyGaps`](ManyGaps.lean).
For every n, infinitely many points of the original representation
each have at least n distinct gaps.

For a complete red tripartite graph, one of the three parts
has at most countably many points with finitely many gaps.
Otherwise choose a countable family of candidates from the first
part. In the second part choose a countable family avoiding all their
gaps. In the third part choose one vertex avoiding the gaps of both
families. Choose a second vertex and then a first vertex avoiding
the gaps of the vertices already chosen. This violates the triangle
condition. [JointGaps.lean](JointGaps.lean) uses uncountable blocks
at each index to preserve the desired order after removing the
countable exception set.

To get uniformity over the original base, colour a triple by its
three labels from every old point. Well-order the set C of possible
colours. In the lexicographic power of an order I with coordinates
in C, every such colouring has a monochromatic copy of I.
Otherwise at coordinate c, for every prefix, one could pick a value
that rules out colour c for every continuation. Recursion would
produce a sequence of no colour. [JointUniform.lean](JointUniform.lean)
uses an extra copy at each index to guarantee that all three chains
are disjoint from the old base.

#### Directed paths between roots

If p and q are distinct roots, every w on p → w → q or q → w → p
is blue to every other common red neighbour of p,q. A red edge
would have to close two triangles in opposite directions. In
particular all these w form a blue chain and each is blue to all
the x's and y's. Suppose for one pair x,y every path between roots
has x < w < y. For y < m < x the blue square forces m red to each
w. Paths in the two directions then force m blue to every root,
provided there are at least two roots
([JointRootPaths.lean](JointRootPaths.lean)).

### Infinite alternation at one end

A high probe is a choice of points passing arbitrarily large finite
tests. For each old point z, eventually the sample is red to z or
above z. A low probe uses the reverse blue comparison. The word
“eventually” refers to the fixed ultrafilter on finite tests.
Each such probe has a **signed column**, the function assigning to
every z the eventual label from z to the sample. Write [P,Q] for
the label obtained by sampling P first and Q afterwards.

If two distinct columns at one end have probes seeing one another
in blue in both sampling orders, we can interleave the probes
([EndColumns.lean](EndColumns.lean)). Take a point z distinguishing
the columns. Choose successive pairs of samples with the prescribed
labels from z, requiring all earlier samples to see each new one
in the same blue direction. At each choice insist that the new
point also has this blue label to future samples of either probe.
Each condition holds on a large set. This yields the alternating
chain in the original representation. The two labels may be opposite
red directions.

#### Counting the columns

Suppose neither end has such a pair of columns. At one end, a probe
P can see at most one column of each red sign. Indeed two columns
with the same sign from P must see each other in blue in both orders
by the red triangle rule. Any six distinct columns would therefore
give at most twelve directed red contacts, but each of the fifteen
unordered pairs needs one. By [EndCard.lean](EndCard.lean) there
are at most five columns. Every ordinary vertex sees a column of
each red sign by [extreme sampling](Returns.lean). Since the list
is finite the same holds for every probe. The first red target
colours the ordinary vertices properly, so the [four-colour lower
bound](Four.lean) applies.

For each sign, mapping each column to its target at a given end is
injective on either source end. Two probes with the same target of
that sign cannot make a red contact in either order. Thus both ends
have the same size, and each sign acts by a permutation within one
end ([EndTargetMaps.lean](EndTargetMaps.lean)). Write U,V for these
permutations. If U(i) = V(j), the common target forces V(i) = j or
U(j) = i by cyclicity. This makes one permutation the square of the
other, with a single orbit ([EndPermutations.lean](EndPermutations.lean)).
After choosing the red sign convention the two permutations advance
by one and two places respectively.

For four columns each ordinary point must see two consecutive red
targets. Its first target advances by one or two along every red
arrow. For two consecutive colours, a blue edge would require a
red path of length two between them advancing by one in total,
which is impossible. Thus blue edges preserve parity. Every red
edge admits two blue steps, so every red arrow must advance by two.
This cannot close a red triangle ([EndFour.lean](EndFour.lean)).

#### The five-column case

Number the high columns Hᵢ cyclically and the low columns Lᵢ so
that [Hᵢ,Hᵢ₊₁] and [Lᵢ,Hᵢ₊₁] have the first red sign,
and [Hᵢ,Hᵢ₊₂] the reverse sign
([EndNumbering.lean](EndNumbering.lean)). For a red [L,H], choose
a simultaneous return h < w < l with h,l meeting any prescribed
finite tests of H,L. This gives a single middle probe W. For every
earlier probe P its label to W is nonzero and satisfies both
triangle constraints with [P,H] and [P,L]. For earlier probes P,Q,
the labels [P,Q], [Q,W], [P,W] also form an allowed triangle.
This step uses [EndReturnColumn.lean](EndReturnColumn.lean).

Colour each point by its first high target modulo five. For any
pair x,y, rotate both numberings to give x colour zero. The ten
end probes and x,y satisfy [these finite tests](EndGrid.lean)
by [EndGridRealize.lean](EndGridRealize.lean). The tests exclude
a forward red edge with y of colour four, and a forward blue edge
with y of colour one or two. [EndGridConflict.lean](EndGridConflict.lean)
checks the exclusions by narrowing the possible labels, with 85
case splits across the two proofs. The optional
[generator](generate_end_grid.py) uses only the Python standard
library. Lean verifies each implication on the five labels and all
applications of those implications. These three forbidden differences
give the [pentagon obstruction](EndPentagon.lean) of
[Arrows.lean](Arrows.lean), completing the contradiction.

### Forcing the two colours to differ

The stronger conclusion [`catalogRedBlue`](ForcedRedBlue.lean)
requires a point distinguishing the two columns by **membership**
in their red supports. At a given end b, every point outside a
support sees its samples with blue label b. Thus two different
supports with blue contact in both sampling orders give exactly the
desired [alternation](UnsignedAlternation.lean).

Assume there is no such pair at either end. Count supports instead
of signed columns. Every pair of distinct supports at the same end
still needs a red contact in some sampling order. The same count as
before gives at most five supports. Every point has a unique target
support for each red sign. Its two targets U,V can now coincide.
In that case different probes for the same support can realize
different signs at the point ([UnsignedEnd.lean](UnsignedEnd.lean)).

If x → y then, at each end,

```
U(x) ≠ U(y)     V(x) ≠ V(y)     U(x) ≠ V(y).
```

Indeed, a common target is red to both points for every choice of
representative. A red triangle through x → y has only one possible
orientation. These inequalities also apply to probe targets, by
sampling the two points in order. Each sign defines an injection
from supports at either end into supports at either end. The two
sizes are therefore equal and every injection is onto
([UnsignedTargets.lean](UnsignedTargets.lean)). Changing a single
representative leaves all four of its targets unchanged, since
the other representatives use all the other values. This permits
the inequalities to be applied even to a sign realized only after
changing a representative ([UnsignedInvariant.lean](UnsignedInvariant.lean)).
Proper colouring by U again gives at least four supports.

#### Five supports at each end

There are ten pairs to cover on each side and ten targets counted
with multiplicity. No two targets at the same end as their source
can coincide. [UnsignedNumbering.lean](UnsignedNumbering.lean)
therefore gives the earlier cyclic high numbering. Number the lows
so that the first high target of Lᵢ is Hᵢ. Choose a simultaneous
return Hᵢ < Wᵢ < Lᵢ for each i, in the sense of finite tests.

If a class misses both endpoints of one return, all its representatives
see the middle in red. Suppose a probe P targets that class with sign d.
Sample an ordinary point of P keeping its label to the middle, then
choose a representative giving sign d at this point. The red triangle
rule excludes d as the label from P to the middle. This argument is
[`forceSign`](UnsignedGridRealize.lean). It applies even if P has
both signs aimed at the same support.

There is one more test. Sample h from H₀ and l from L₁, keeping their
targets and labels to the five middles. For h ≠ l there must be a z
with z → h and z < l. The [splitter lemma](UnsignedSplitter.lean)
keeps the resulting constraints at all five middles.
[UnsignedGridConflict.lean](UnsignedGridConflict.lean) rules out a
coincidence of the mixed targets at either row numbered zero by 60
case splits in total. Rotating the numbering gives this at every row.
Now the [pentagon argument](UnsignedRegular.lean) applies. It only
needs exact signs on the ten distinguished rows. At ordinary points
a signed target just has to give a red contact. This proves
[`noFive`](UnsignedFive.lean).

#### Four supports at each end

A row records the ordered pair of high targets and the ordered pair
of low targets. [UnsignedFourNumbering.lean](UnsignedFourNumbering.lean)
puts the high targets of the four high representatives into one of
three forms. Again number the low representatives by their first high
targets. Enumerate the other three permutations on the low rows,
then test each high row against all the low rows before combining the
four choices. The [coverage proof](UnsignedFourCases.lean) uses the
three inequalities above, injectivity and the required contacts at
each end. [UnsignedFourCoverage.lean](UnsignedFourCoverage.lean)
checks that the resulting lists match the 43, 65 and 43 exclusions
for the three forms.

For each array select one or two mixed pairs in red contact. Mark
each ordinary point with its labels to the corresponding return
middles. A mark of 3 requires a hit on the low endpoint, and 4
requires a hit on the high one. Every ordinary point must realize
each required label to a point of the corresponding representative's
row. When two signs have a common target, both tests are required
and may use different points. After fixing the second point, every
allowed pair of labels from the two points to a third needs a
witness with a legal row and mark
([UnsignedFourRealize.lean](UnsignedFourRealize.lean)).

The [verifier](UnsignedFourCheck.lean) deletes a marked row when one
required label has no possible second point. For each possible mark
on that point it checks a triangle failure, an earlier deletion, or
a specific missing witness. Each [certificate](UnsignedFourConflict.lean)
ends by deleting every mark on one required row. This gives
[`noFour`](UnsignedNoFour.lean), completing the argument. The
[grid generator](generate_end_grid.py) and
[four-support search](generate_unsigned_four.py) are optional.
Lean checks both coverage and the contradictions without invoking
Python.

### When mixed chains and rooted extensions are both excluded

[`catalogExtremeCases`](ExtremeCases.lean) leaves two possibilities
under these hypotheses. Both are now excluded by the argument above.
The earlier conditional results are recorded here for reference.

* Suppose an extreme A can be sampled in Q while Q samples miss A.
  Then A is a **leaf** of a return with opposite end B as centre
  and middle support C as the other leaf. The Q samples can be
  chosen inside C alone. In fact A and C cannot be sampled inside
  each other in either direction. To see why, the opposite contact
  argument above still works, since two successive asymmetric
  contacts between opposite extreme directions would force mixed
  chains ([MixedChain.lean](MixedChain.lean)). Both ends cannot miss
  the middle by [MixedReturn.lean](MixedReturn.lean). Both cannot be
  forced into the middle either, by the triangle obstruction
  [`EndReturn.noBoth`](ExtremeCentre.lean). A cannot be the centre
  by the local cover argument.
* Otherwise take any A sampled in B with extreme B samples outside
  A in direction b. Write < for b. There is a **nonempty common
  upper region** U inside B. A point z lies in U if every possible
  first column places the new x below z. If z is in U and z < w,
  then w is in A or U. Both possibilities occur above every z in U.
  One finite test for A excludes all of U.

Here is the nesting argument for the second case
([ExtremeCut.lean](ExtremeCut.lean)). If two columns put z below x
and w above x in opposite ways, choose successive samples x and x′
giving z < x < w < x′ < z. The diagonal forces x red to x′,
impossible since x belongs to B and A and B are disjoint. Thus on
any finite test one column can put x above every point outside A
that any column can put below x. If U were empty this would give
extreme A samples inside B. To see why U lies in B, any point t
outside both supports lies below a sufficiently late extreme y.
For every fixed column we may take this y below the next x, since
otherwise the rotation would give an earlier extreme asymmetry.
So t lies below x as well. Finally, arbitrarily accurate A samples
in U would give a column with internal direction 7 − b, yielding
mixed chains. This proves the finite exclusion.

There is also a family of neighbours at the same end covering A.
For t in A choose a red sign missing at t inside A. Using that sign,
take w red to t and above a point of U. Then w belongs to U.
Every sufficiently extreme h with the same sign at t is blue to w,
so w < h and h belongs to U as well. The resulting limit H contains
t. Ordinary B samples must eventually lie in H, and ordinary H
samples in B, since an earlier extreme asymmetry has been excluded.
Yet ordinary A samples eventually avoid H and ordinary H samples
avoid A. See [`UpperCut.contacts`](UpperNeighbours.lean).

In fact every limit P with extreme samples outside both U and A
in direction b contains U. When testing u in U, a sample p of
this kind cannot satisfy u < p. Thus every limit with extreme
samples in U and every such P have reciprocal contact, by
[`upperContacts`](UpperNeighbours.lean). If two such P have even
one-way ordinary contact, U must be independent, since it lies
in the intersection of those two limits.

### Diagonal midpoints

Write x < y for blue label b throughout this argument. For an
aligned half-graph choose a point zᵢ with yᵢ < zᵢ < xᵢ. If i < j,
then zᵢ is red to xⱼ and yᵢ is red to zⱼ, by the blue squares through
xⱼ and yᵢ. Thin the three sequences together. If zᵢ also sees yⱼ in
red then z₀ is a common red neighbour of the original tails.
Otherwise y,z give a second half-graph. If xᵢ sees zⱼ in red then
x₀ is a common red neighbour of those tails. The remaining case
gives the third half-graph z,x. Only strict inequalities between
indices are needed, since staggering the indices recovers the
diagonal. See [HalfGraphRing.lean](HalfGraphRing.lean).

There is a related constraint when x increases and y decreases.
If there is no common red neighbour of a half-graph and no
half-graph with parallel chains, **any** choice of the zᵢ has
a subsequence with yⱼ < zⱼ < yᵢ < zᵢ for i < j. Along that
subsequence z,x form another mixed half-graph or the only blue
pairs between them are the diagonal pairs. See
[`OrderedHalfGraph.interleave`](MixedHalfGraph.lean).

### Why alignment alone gives finite tests at the ends

Assume all half-graphs are aligned. An end B is a limiting red
neighbourhood whose samples can be taken above every point of
a finite test that they miss, or below all such points. For an
arbitrary limit A, write A adjacent to B when A can be sampled
arbitrarily accurately inside B. Then B can also be sampled
**at its end** inside A. Both decisions have finite tests.
This statement distinguishes extreme samples of B from ordinary
samples of B. It asserts no symmetry between two arbitrary
interior limits.

Here is the hard direction of [EndContacts.lean](EndContacts.lean).
Suppose A has samples in B while extreme samples of B can avoid A.
Alternating them gives an ordered half-graph x,y. The finite sets
remember earlier points, even after Ramsey thinning
([`Samples.asymmetric`](HalfContacts.lean)). The y samples are
extreme over the previous points. Alignment forces the same
direction on x and on the blue cross edges. Use that direction
as <, and write → for the red cross label. In each row take

* the red pair u,v with a reverse midpoint v < m < u,
* a later blue pair x < y with a red path x → l → y,
* a further midpoint y < z < l.

The original indices, in order, are those of the pair u,v,
then y, then x. When making the finite tests we can include witnesses
for every such choice from earlier points. Hence v and y are high
over **all seven roles** of earlier rows. Thin again to make each
label from an earlier role to a later role constant. An asymmetric
red pair of roles would give a half-graph and so must obey alignment.
[`EndSwitch.impossible`](EndSwitch.lean) rules out this table by
finite deductions from the triangle table on five labels.

The converse is shorter. When the first chain is sampled at an
end, its later points have the same blue comparison with earlier
points of both chains that they miss. This makes its internal
direction opposite to the blue cross direction. The finite tests
also give [positive tests](EndPositive.lean) for distinguishing
members from nonmembers and [exclude opposing internal signs](EndInternal.lean)
when only one sample family is extreme.

The two finite tests form [`EndAgreement`](EndContacts.lean).
The rest of the contradiction uses only these tests. Its failure
in every representation gives the asymmetric contact just described.

### Five successive returns

[EndReturn.lean](EndReturn.lean) retains the signs, both extreme
comparisons and the middle support when completing a simultaneous
edge by a blue return. The three supports cover the base. Exactly
two of their three contacts hold, using the middle as the ordinary
sample in contacts with an end. The triangle case would put the
two ends of a blue edge in two double intersections. A red path
of the appropriate sign between those points has its middle outside
all three supports ([EndPath.lean](EndPath.lean)).

For the next argument [`not_separatedEnds`](AlignedMixedEdge.lean)
needs only three local conditions. Extreme contacts force reverse
ordinary contact, ordinary contacts with a shared point force reverse
extreme contact, and opposite ends have no extreme contact. In a
return, the last condition and the cover put both extreme samples
in the middle support, so ordinary middle samples must lie in both
ends. At a point shared by both ends, testing the simultaneous red
edge fixes the red direction inside each end
([`secondSign`](EndPair.lean)). These tests suffice without full
agreement between ordinary and extreme contacts.

Starting
at the low end, choose successive simultaneous red arrows through
A,B,C,D,E,H at alternating ends. Denote the five middle supports
by P,Q,R,S,T. These are arrows between samples. The consecutive
limits themselves are nonadjacent.

* At each turn the two outer ends are adjacent. No point belongs
  to three consecutive middle supports. Indeed the middle sample
  of the central return can be tested against both neighbours at
  once. A point in all three would have both red signs to that
  sample ([EndPair.lean](EndPair.lean)).
* Choose the B sample v and P sample p simultaneously. The path
  v → z → p gives a point z in A and C with an internal arrow in A.
  It misses B. This fixes the sign from C to A on sufficiently good
  samples. Repeating the argument at subsequent turns shows that
  z misses D and E ([EndBend.lean](EndBend.lean),
  [EndChord.lean](EndChord.lean), [EndSkip.lean](EndSkip.lean)).
* The point z also misses H. If B meets H, an internal arrow would
  oppose the chord from H to D. Otherwise H samples lie in P and Q,
  giving incompatible signs on their edges to p. Hence z lies in
  S and T by the covers.
* T must meet B or C. Otherwise a T sample lies in Q,R,S
  ([EndLast.lean](EndLast.lean)). In the first case v lies in T
  and v → z contradicts the direction at S and T. In the second
  case the next bend gives a directed red path inside T.

This proves [`alignedMixedEdge`](AlignedMixedEdge.lean).
[EndCentres.lean](EndCentres.lean) places the centre of a return at
one endpoint of that edge. [EndDiagram.lean](EndDiagram.lean)
also gives a coherent choice of signs for contacts between ends.

### Why a centred return contradicts end agreement

Orient the red contacts between ends by the signs in the diagram.
Fix the sign of the first centred edge. For each edge I → J under
consideration, the end I is its centre and the ends have opposite
blue directions. A third support W covers the base together with
I and J. W meets I and misses J.

* Two returns with the same centre can [exchange their leaves](CentredSwap.lean)
  in the cover. Their leaves cannot meet. A [triangle through
  the edge](EndOpen.lean) and the [directions in such triangles](EndSingle.lean)
  give a [predecessor](MotionBefore.lean) with the same sign.
* Take four successive edges A → B → C → D → E with third supports
  W,U,V,T. A marker samples one of these supports together with
  the comparisons from its return. To see that a U marker must
  belong to W, put an extreme C sample and that U marker between
  two W markers. Failure gives a blue path against the W chain,
  with the intermediate diagonal blue, hence a forbidden blue
  triangle ([MarkerContacts.lean](MarkerContacts.lean)).
  At any point of W ∩ U the
  signs towards sufficiently accurate W and U markers are opposite
  ([MotionMiddles.lean](MotionMiddles.lean)). The same holds for
  U ∩ V. This prevents a T marker in U ∩ V from also belonging to W.
  A [red path through a point outside D and T](CentredBend.lean)
  and [blue comparisons](CentredCompare.lean) then force W to meet D
  and T to meet A. A contact between A and E would give opposed
  internal signs. This proves [the four-step rule](MotionFour.lean).
* A [fifth edge](MotionShortcut.lean) E → J forces a direct edge
  A → J of the chosen sign. Fix J → K. Among predecessors E of J,
  [maximize by inclusion](MaximalEnd.lean) the set of contacts
  with ends F of J's blue direction that miss J and start a centred
  edge of the chosen sign. Each chain of candidates has
  an upper bound by clustering, since the prescribed contacts
  with J and K persist.
* Prepend four steps to E → J as above. A is again a predecessor
  of J. For every tested F meeting E the same shortcut works with
  E → F as the last step, so A retains all those contacts. But
  B misses J by the four-step rule and starts B → C. It meets A
  and misses E, contradicting [maximality](MotionImpossible.lean).

This proves [`not_endAgreement`](ForcedNonaligned.lean), hence
also [`not_allAligned`](ForcedNonaligned.lean). The proof never
assumes symmetric contact between arbitrary interior limits.

## Proof structure

[Separator.lean](Separator.lean) checks the numerical table and proves that
if blocks L and H cover the complement of W and no blue edge goes from H to L,
then W contains a red edge. The key step is `sandwich`. Suppose x in L precedes
y in W and y has no red neighbour in W. Choose a later z with the missing red
sign at x. Then z belongs to W and has a red neighbour p in W with `p < x`.
This follows by matching the signs of two red edges in a blue square.

[Returns.lean](Returns.lean) constructs low and high points in either signed
red neighbourhood of a prescribed point. It also shows that any separator
as above must be infinite.

[Star.lean](Star.lean) proves `separatorAway`. Every such W still has
a red edge after removing any one vertex e. Suppose all red edges of W
meet e and fix one, with other endpoint w. If x is in L below e, it
cannot be below any point y of W other than e. Indeed, `sandwichAt`
would give a red edge in W with one endpoint below x and the other
red to x. Neither could be e. Dually, an H point above e cannot
have a predecessor in W other than e.

Take a common blue successor of e and w. It cannot belong to H.
If it lies in L, call it x and choose a point z above e with the
red sign missing at x in L. To see that z cannot lie in H, take
u below e with this same sign at x. Then `u < z`, forcing u into H.
Choose v below z with the missing sign at u in H. This forces v into L.
A point t below v with the original sign at x satisfies `t < z`,
forcing t into H in violation of the cut.

Thus some z in W lies above e. Take a successor of z matching the
red sign of e at w. It lies above e and must belong to L. Reversing
blue gives a point below e in H matching the same sign at w. The
two points are blue comparable, contradicting the cut. When W is a
block, it also excludes red triangles. Pairwise intersecting edges
would then have a common centre, so `separatorMatching` gives two
disjoint edges. In [Aligned.lean](Aligned.lean), `twoPagesTest`
transfers all four endpoints to a finite test by the limiting column.

[Recurrence.lean](Recurrence.lean) takes an ultrafilter limit of the labels
from each old point to the intermediate point w. The blue sides of the limit
form L and H, and the red contacts form W. Some side supplies arbitrarily
accurate realizations of the limit column. Reverse blue if necessary so it is L.

The proof of `recurrentEnds` assumes all internal red edges of W have **both**
endpoints in a finite set E. The square argument and extreme points then
prohibit forward blue edges from L to W outside E. Only finitely many points
of H outside L can lie above a point of W outside E. This last bound uses
`finiteSide`, which also implies that deleting any finite set cannot leave
a union of two blocks. Two realizations of the limit column agreeing on those
finitely many upper points force a contradiction by mixed witnesses.

## Blue pasts and futures

[Cones.lean](Cones.lean) proves `twoAbove`. Fix x. Given a finite test
choose h high with either prescribed red sign at x and take `h < w < x`.
For every tested y with `x < y`, either y is red to h or `y < h`.
In the latter case `y < h < w < x < y` forces the diagonal yw to be red.
Taking limits of these two red neighbourhoods gives two blocks covering
the entire blue future of x. The same argument works for the past.
One block never suffices since every point in the future has both signs
of red contact inside the future, by `bracket`.

Thus four colours always suffice on either side of x. If the whole graph
requires six, one finite test requires four in the future of every point
low over that test. Otherwise the remaining points of the test, all red
to the low point, could take two more colours. This also holds with high
and low reversed.

## Three colours on a high region

Fix p and call a point x above p sparse if it has only finitely many
red contacts below p. Suppose that for some finite test F, every point
above p that is high over F is sparse. Then three colours suffice on
all points high over a possibly larger finite test
(`EventuallySparse.three` in [SparseCones.lean](SparseCones.lean)).
In particular, if every high region needs four or more colours, every
p has arbitrarily high successors with infinitely many red contacts
below p. These results also hold with blue reversed.

After testing p, the high points are either sparse or red to p.
Both sets are blocks. If the sparse set is independent, this gives
three colours immediately. Otherwise take a sparse edge x → y.
Every sufficiently high red neighbour h of p is red to both endpoints
by `SparseAcross.hit`, so y → h → x. Such neighbours are independent.

In this second case every high region contains a red triangle.
Choose v arbitrarily high with x → v. It cannot be red to p since
that would force v → x. Hence v is sparse. Applying the same argument
to x → v gives an arbitrarily high sparse u with u → v. A sufficiently
high red neighbour of p now completes u → v.

## Shared blue paths to a prescribed root

[Midpoints.lean](Midpoints.lean) fixes x and one signed red
neighbourhood N of x. Choose either blue direction and denote it by <.
By `catalogSharedPaths` there are two distinct p,q in N with infinitely
many common returns

    p < w < x     q < w < x.

To see this, use the two limiting blocks A,B from `twoAbove`, for
high points h in N and midpoints h < w < x respectively. Some y above
x lies in B because A cannot contain the whole blue future. By
`outsideBlock`, y has a red neighbour p in N outside B. Write P for
the set of all points of N outside B. Any finite sample of P lies below
a common fresh w. Indeed each sampled p satisfies p < h since N is
independent, and p is blue to w since it lies outside B.

Now x < z < p forces z into B by the blue square x < z < p < w < x.
Apply `outsideBlock` again, this time at z. This gives q in P red to z,
necessarily different from p. This argument works for every z between
x and p (`SharedPaths.existsSet`).

By `SharedPaths.alternative`, either some infinite P has the simultaneous
return property for each finite sample or we obtain two blue chains
hᵢ,wᵢ avoiding any finite set, with hᵢ in N and hᵢ < wᵢ < x. The label
from hᵢ to wⱼ for i < j is fixed and red. In the opposite index order
the label is again fixed, either red or giving wᵢ < hⱼ for i < j.
In the latter case wᵢ < wⱼ too.

Indeed if P is finite include all of P in the tests. This puts h
inside B and w outside B. Otherwise `outsideBlock` at w would require
w to see a member of P in red. Put all earlier rows in each new test.
Then every earlier h is red to the new w and every earlier w is blue
to it. Thin the rows to fix the labels.

## Finite total domination

[Dominating.lean](Dominating.lean) proves `bypass`. For any two points
there is a forward blue walk of at most eight edges between them, with
internal vertices avoiding any prescribed finite set E. For a red pair
x,y, choose h high with the same red sign as x at y. Then `x < h`.
Choose l low with the same red sign as y at h, so `l < y`. A middle
point w on `h < w < l` avoids E since h is high over E. For a general
pair, first choose z red to x and low over E and y. The step from z to y
is either blue in the required direction or can itself use four steps.

By `uncoveredAway`, there is a finite set F disjoint from E that no two
red neighbourhoods cover. For each v there must be a point in F distinct
from v and outside its blue future. Otherwise the two centres h,w from
`coverAbove` would cover F, since h is also red to v. The dual statement
holds for the past. Add the internal vertices of the walks between all
ordered pairs of F. If v has no red neighbour in this enlargement, it
has both an incoming and an outgoing blue edge to F. An outgoing blue
edge propagates along the entire walk to the other endpoint, a
contradiction. The enlarged set is a finite total dominating set outside
E. Repeating this gives `catalogDominating`.

## Independent separators

The goal of this part is [five colours for the whole graph](CutFive.lean).
Several intermediate results assume six colours and derive increasingly
restrictive conditions on the separator. The final colouring shows
these conditions cannot hold together.


[Walls.lean](Walls.lean) studies a partition into L, H and an independent
set W with no blue edge from H to L. Assume W is nonempty. For each x
in L below some point of W, `sandwich` forces both red signs at x
within L. If L is nonempty there are infinitely many such x.

To see this, take y in W and a red neighbour v in L, obtained by asking
for a red neighbour below a point of L. Take a common blue predecessor
i of y and v. If i is in L it already has the desired exit. Otherwise
it lies in W. Choose x below i with the sign of v at y. This forces
`x < v` and puts x in L. The resulting directed red path inside L
prevents a sufficiently low red neighbour of y from being in H.
Repeating with that low neighbour as v gives a fresh exit, proving
`manyExits`. Reversing blue treats H.

The finite consequence `exitTest` enlarges a sample F to G. If a point z
outside G completes no red edge in G, every blue direction represented
at z on F gives a directed red path in G on that same side of z. Its
centre can avoid any prescribed finite set. The proof takes a limiting
column of hypothetical counterexamples. Total domination ensures a
nonempty red class, which is independent by the absence of completed
edges. In the six-colour case, `twoExits` forces both directions on one
fixed test. These restrictions apply in particular when z has only one
red sign on G.

### Signed tails in an independent separator

Suppose L, H and W are nonempty, W is independent, and no point of H
precedes a point of L. Here L and H need not be blocks. Consider an
exit x < y from L to W. For each red sign at x there is a neighbour
of that sign either in L below y or in W
([`IndependentCut.atExit`](IndependentEnds.lean)). Choose u < y < v
with the prescribed sign at both u and v. If u is in H, then v cannot
be in L since u < v. It cannot be in H either, since v < p < x would
put p in W and force the diagonal py red. Thus v is in W.

Some l in L is red to t in W with **no** p in W on t < p < l
(`IndependentCut.obstruction`). Suppose otherwise. Every x < y as
above then lies below every later member z of W. Indeed, if x and z
are red, choose z < p < x through W. The square forces yp red.

Take an exit x < y and the two neighbours u,v of opposite signs
given by `atExit`. Each neighbour in W must be below y by the preceding
observation. Choose l low over x,u,v and a directed red path in L,
with l red to y. The path excludes l from H and independence excludes
it from W. Take y < p < l through W. Then x,u,v all lie below p.
Since l is low, all three must be red to l. Their directed red path
makes that impossible.

Now consider the obstructed pair l,t. Every sufficiently late h of
the same sign as t at l belongs to W. A directed red path in H excludes
membership in L. If h belongs to H then h < p < l puts p in W,
forcing t < p. This also proves that **every** midpoint h < p < l
for these h belongs to L (`IndependentCut.signedTail`).

Take h high over any finite test. Each tested upper point is red to
h or lies below h and is therefore red to p. Passing to a limit gives
a cover of H by two blocks (`IndependentCut.twoBlocks`). Interchanging
L and H and reversing blue gives the corresponding result on L.

[TailCuts.lean](TailCuts.lean) treats the case where H needs four
colours. A finite sample supplies a red edge of H below every
sufficiently high point w. Otherwise take a limit of the red
neighbourhoods of counterexamples. This gives a block with
independent complement in H, allowing three colours.

Every point of L above w completes this red edge by the cut.
Hence all such points are independent (`IndependentCut.highIndependent`).
On the returns w < q < l above, one fixed edge works for arbitrarily
high w in W. The set A of all points of L above any of these w is
therefore independent. If p in A lies below one such w, both red signs
at p occur above w, and every such witness belongs to W. Membership
in L would violate independence of A, and membership in H would give
a crossing red edge with a blue midpoint in W in each direction,
contrary to the blue square (`IndependentCut.commonChain`).

[SeparatedSix.lean](SeparatedSix.lean) puts **both signed tails at
a single lower point** when H needs four colours. Start with a signed
tail in W at l in L. A fixed red edge ij of H lies below arbitrarily
high h on this tail. Return by h < p < l through L. Choose v above p
of the same sign at l as h. Then h < v by comparability, so v is still
on the tail. Choose a later w there with i,j below w as well
(`IndependentCut.sharedEdge`).

For either red sign choose q above w of that sign at p. If q lies in L,
both p and q complete ij, impossible since they are red-adjacent. If
q lies in H, a midpoint s with q < s < p belongs to W. This gives
v < w < s < v by independence. Thus q lies in W and the same argument
rules out a return q < s < p through W. Applying the signed tail
argument to both signs gives `IndependentCut.bothTails`. Every return
from either tail to p goes through L.

### Iterating returns in one rich block

Still assume that H requires four colours. By
[`IndependentCut.iteration`](TailIteration.lean) one can fix a finite
threshold G. Put p in A if p is in L and there are h,v in W with
h < p < v and h high over G. For every p in A, both signed orders
at p have tails contained in W. From every sufficiently late point
u in either tail, **every** return u < q < p has q in A. The cutoff
within each signed order can depend on p and the sign.

To choose G, start with the finite sample of upper edges used above.
For any such edge that does not recur below arbitrarily high members
of W, include a finite test excluding it. Thus the edge below h can
also be placed below a later member of W above v. The proof of
`bothTails` now works at every p in A. To see that q belongs to A,
take u late enough to be high over G. Choose a neighbour of p with
the same sign as u that lies above q. It comes after u in the signed
order, so is in W, providing the required exit. The construction of
`bothTails` also supplies p in A avoiding any finite set by taking h
high over that set.

[TailUpper.lean](TailUpper.lean) uses the fixed threshold G and
assumes L and W are disjoint. For a finite sample of A, choose
a cutoff for each of its two signed tails at every sampled point.
If h in W lies above all these cutoffs, a point q in L above h cannot
be red to any sampled point. Otherwise q comes after the corresponding
cutoff in that signed order, forcing q into W (`IndependentCut.avoid`).

Every finite sample of A has a common blue predecessor in A. Given a
predecessor p of the previous sample, take a return h < q < p from
a sufficiently high member of one of its tails. Then q is still below
the old sample by the preceding paragraph. If the new point x does
not lie above q, it equals q or precedes it. Repeat the construction
at x, testing q as well. This gives a predecessor of the enlarged
sample (`IndependentCut.lowerBound`).

Finally take a common predecessor p and a further such return h < q < p,
with h high over the sample. Every sampled x satisfies q < x, so h
cannot lie above x. Thus h is red to every sampled x. Taking a limit
shows that **A itself is a block** (`IndependentCut.richIteration`).

### Why four colours are impossible on one side

Assume throughout that W is disjoint from both sides. First, the
set A above is actually independent. Suppose p in A and x with both
tails are red neighbours. Go far out on the signed tail at p that
contains x, choosing h above x. Return by h < q < p with q in A.
By `avoid`, q is blue to x and hence x < q. Repeat at x to get
p < u < x, this time avoiding a red edge from q as well. But the
square q < p < u < x < q forces that very red edge
([`IndependentCut.noRedBoth`](TailIndependent.lean)).

[CoreRed.lean](CoreRed.lean) compares the signs on a return
p < y < z < t < p, with p,t in A and y,z in W and z high over G.
Suppose that for each x in L red to p and y with x < t < p for
some t in A, there is no v in W with y < v < x.

Write d for the sign from p to z and e for the sign from t to y.
Choose x with sign d from p and sign e to y. Then x is blue to t
by their common sign to y, and blue to z by their common sign from p.
If t < x, then z < x. This excludes x in H by the crossing square
and excludes x in L by independence of A. Indeed x has an exit to W
by taking a later point of the signed order at p. Since x is red to
y it is outside W, so x < t and x belongs to L.

By the hypothesis on x, the sign e at x gives a tail in W. Take a
late w there and return by w < r < x. As before r is in A. Thus
r < t < p implies r < p. The square p < y < w < r < p forces pw
red. The red triangle p,x,w gives **e = d** and the sign from p to w
is opposite d. Applying the same sign comparison to this new square
shows that r has the opposite sign to y as well
(`IndependentCut.compareReturn`).

Both choices of d occur by taking z late on either tail at p.
The resulting points x₁,x₂ are blue to each other since a red edge
could not complete cyclic triangles with both p and y. Suppose
x₁ < x₂. Then r₁ < x₁ < x₂ gives r₁ < x₂ by their matching signs
to y. Now w₁ < r₁ < x₂ gives w₁ < x₂ by their matching signs from p.
This puts x₂ in A, contradicting its red edge to p. The other order
gives the same contradiction (`IndependentCut.coreRed`).

[TailBound.lean](TailBound.lean) supplies the missing hypothesis
on x. Fix a in A and a blue exit a < o to W. Choose a cutoff in W
in each signed order at a beyond which every point belongs to W and
is high over G. The cutoffs exist by the same argument that puts
returns back in A. Take u in W later than both cutoffs and o on
one of the tails, and return by u < p < a. Take y in W with p < y,
so u < y.

Suppose y < v < x through W, with x red to p and x < t < p for
some t in A. Then x cannot be red to a. Otherwise v lies above the
appropriate cutoff and below x, forcing x onto that tail in W.
Since t < a by independence, x < a follows. Now a < o < v < x < a
forces v red to a. Thus **v itself is high over G**. This puts x
in A because it also has an exit to W through a signed tail at p.
That contradicts its red edge to p.

This proves `IndependentCut.noIteration` for any nonempty A defined
by such a threshold G with both tails at every member. The four-colour
assumption on H provides exactly such a set. Therefore H admits three
colours (`IndependentCut.threeColours`). Reversing blue gives the
same bound for L.

### Choosing where a return fails

The contradiction also applies to **any nonempty subset A of
Between above G that is closed under blue predecessors within that
set**. If every member has both signs returning, all sufficiently
late returns go to A by downward closure. Hence A is independent as
before. There is a subtlety in applying the comparison argument.
A neighbour x of p lying above z might be in Between without being
in the chosen subset A. After fixing p, raise the threshold for z to
avoid red edges to p by `avoid`. At the next return, raise it again
to avoid red edges to t. This gives r < t < p and r < p, and rules
out the final inequality w₁ < x₂ directly. In the last paragraph of
the argument starting from a, the point x is below a, so it really
is in A. See [`noLowerIteration`](TailBound.lean).

[LowerSample.lean](LowerSample.lean) uses this stronger result to put
a point missing a sign **below any finite chain of centres with both
returning signs**, beyond any threshold. Include the avoidance tests
for the chain and restrict to predecessors of every chain member.
This set is closed downwards by avoidance. A return at the minimum
of the chain witnesses nonemptiness. At the resulting p with a missing
sign, take h in W high over the sample with h < p. Every chain member
is red to h since it lies above p. Applying this on every finite
sample and passing to a limit yields [`coverSample`](CutCover.lean).
The limiting block can be required to contain an arbitrary independent
set of centres with both returning signs, even an infinite one.

### Iteration without a colour assumption

[CutFree.lean](CutFree.lean) calls an upper point i recurrent if it
precedes arbitrarily high members of W. Fix such an i. Let A consist
of lower points p red to i with a blue exit p < v to W. This is a
block, being contained in the red neighbourhood of i.

At every p in A the signed order through i ends in W. Choose w in W
above i and v. Take t above w with the same sign at p as i. Then
i < t by comparability, excluding t from L. A return t < s < p
cannot go through W, since that would give v < w < s < v. Thus t
cannot be in H either. For every later h of this sign we still have
i < h and the same argument applies with t in place of w. On any
return h < q < p we have q in L, red to i by the cut. A neighbour
of p of the same sign above q lies after h and hence in W. Therefore
q also belongs to A. In particular **one infinite block supports
indefinite iteration with a prescribed sign at each point**
(`IndependentCut.fibreIteration`).

Indeed, fix a directed red path of length two in H. For every
sufficiently high h in W, some vertex i of this path lies below h.
One finite threshold G ensures that any such i is recurrent by
excluding each nonrecurrent vertex. Thus every lower p between
h and a later member of W belongs to one of these three blocks,
since i < h < p forces a red contact. Infinitely many such p exist
for every G by returning from the tail in `signedTail`.

At each such p **both signed tails lie in W with all returns in L,
or entire opposite tails form a red rectangle in H and W**
(`IndependentCut.bothOrRectangle`). Suppose the other sign fails.
Every sufficiently late neighbour j of this sign lies outside L
by the directed path in H. Membership in W would put j above v,
ruling out any return through W and giving the missing tail by
`signedTailOfNoReturn`. Thus j lies in H. If j preceded any member
of W above v, the construction with w would again give the missing
tail. But j < s < p through W implies j cannot lie above any such
member either. Hence j is red to all of W above v, including the
late part of the first tail. The rectangle contradicts
[`IntervalEdge.sameEnd`](GapRoot.lean) whenever p is flat, so
convex blue contacts at p suffice to force both tails
(`IndependentCut.bothOfFlat`).

### Rectangles are necessary

[CutRectangle.lean](CutRectangle.lean) shows that every threshold G
gives a lower point p in A missing one of the two returning tails.
Otherwise `closedOfBoth` and `infiniteBetween` would contradict
`noIteration`. Include the thresholds for `bothOrRectangle` and
`bothOfFlat` in the test. Then p has a rectangle and fails flatness.
The test can also exclude any finite set of proposed points, giving
infinitely many such p. Reversing blue gives rectangles in the other
direction on the upper side.

[CutCover.lean](CutCover.lean) gives a stronger form of the colour
bound. All recurrent upper neighbours of p have the same sign from
p, since each supplies a returning tail. On a finite sample, exclude
nonrecurrent upper points from lying below the high h in W with
h < p. Every sampled upper point below h is now red to p in this
one sign, so these points form an independent set. Pass to a limit
of the red neighbourhoods of h. The resulting block A leaves an
independent complement in H, and both kinds of contact can still
be witnessed simultaneously on every finite sample
(`IndependentCut.independentCover`).

[CutCentral.lean](CutCentral.lean) removes the two blocks obtained in
opposite orientations. The remaining points include W, split into
three independent parts according to L, H and W, and lie between
common separator points on each finite sample.

If six colours are necessary, fix a finite witness F. For **any**
proper four-colouring of the union of the blocks, offer each of
the four colours to one of the three remaining parts. Then some red
edge in F outside both blocks has each endpoint seeing every colour
offered to its part on neighbours in F inside the blocks
(`IndependentCut.central`). Indeed each point can take an offered
colour absent from those neighbours, using a fifth colour if none
is available. Only a red edge of the stated kind can violate this
colouring on F.

### Reverse contacts at a cyclic rectangle

[RectangleEnds.lean](RectangleEnds.lean) takes a rectangle at p as in
`IndependentCut.bothOrRectangle`. Write A and B for the two final
segments, with p → A → B → p. Even without a cut, take a in A and
w in B. Choose an incoming neighbour x of p with a < x and an outgoing
neighbour y with w < y. Neither can lie in the corresponding final
segment, so x < w and y < a. The blue square a < x < w < y < a
forces y → x. All such x and y work together and there are infinitely
many on both sides, even when a and w must pass a finite test
(`RectangleEnds.secondRectangle`).

Now assume the cut, with A in H and B in W, and p < v in W.
Every a in A is nonrecurrent, since recurrence would put the end of
the same signed order in W. Thus a is red to all of W above v.
For v < w, the point y lies in L by `IndependentCut.nonrecurrent`.
The witness x either recurs from H or belongs to W before v.
In either case y has an exit to W. Choose an incoming neighbour s
of p with y < s. Then w < y < s forces w < s, putting s in B.

For any finite test F, take w high over F as well. Every incoming
neighbour i of p in H from F has i < w, so i < w < y forces y → i
by the cut and the cyclic triangle at p. As i precedes arbitrarily
high members of B and y has an exit, the outgoing order at y ends
in W, with every sufficiently late return in the fibre of i. Thus
**infinitely many y in Between above the prescribed test are red
neighbours of p and share all the tested upper neighbours of this
opposite sign** (`RectangleEnds.infiniteBetween`).

[CutStars.lean](CutStars.lean) keeps **one fixed upper vertex i and
one sign d at every threshold**. There are infinitely many lower
points p in `Between` of sign d from i with a rectangle. Once p
is fixed, every further threshold still admits infinitely many
lower q in `Between` with sign d from p to q and from q to i.

Indeed, pick i from a set of at most three candidates for p. Its sign
from p must agree with the W tail, since otherwise the other signed
order would end in both H and W. Apply the preceding result with
i in the sample to get the completers q. An ultrafilter on finite
samples fixes i and d once and for all. Enlarging the test by any
finite set excludes it from `Between`, so the resulting p cannot
be confined to a finite set (`IndependentCut.fixedStar`).

### Two-sided gaps from a rectangle of final segments

[RectangleRoot.lean](RectangleRoot.lean) uses no cut. Suppose that in
the signed orders at p there are final segments A and B with
p → A → B → p. Let X consist of the incoming neighbours x of p
above some a in A, and Y of the outgoing neighbours y above some w
in B. Both are infinite. For x and y chosen this way the blue square
a < x < w < y < a gives y → x.

**Every finite subrectangle gives interval gaps in both signed orders**
(`RectangleRoot.doubleIntervals`). Fix y and take x least in a finite
selection from X. In the incoming order take a common blue contact q
of y and a using `IntervalContacts.sharedBlue`. If a < q then q belongs
to X and is red to y. If y < q then w < q, so q belongs to B and is
red to a. Thus q < y and q < a < x give q < x. Take an incoming
neighbour z above y. Then z belongs to B, above the whole of X.
This puts y and every selected x between q and z. Exchanging signs
gives the analogous assertion for every x.

If one y admits no single interval enclosing all of X, repeat the
lower endpoint construction to get xᵢ in X, aᵢ in A and incoming qᵢ
with qᵢ < aᵢ < xᵢ and qᵢ < y < aᵢ. At each stage take xⱼ below all
earlier qᵢ, possible by failure of a common lower endpoint. Thus the
contacts of y alternate between red and blue down an infinite chain.
For i < j the square qᵢ < y < aⱼ < xⱼ < qᵢ forces aⱼ → qᵢ. Thin to
constant labels for aᵢ,aⱼ and qⱼ,aᵢ on increasing indices. The latter
pair is red or satisfies qⱼ < aᵢ via y. In the red case the blue
matching qᵢ < aᵢ has every off-diagonal pair red. In the blue case
even rows and odd columns give a half-graph. This is
`RectangleRoot.Alternates.table`.

Consequently **a signed half-graph or blue matching occurs at p, or
every vertex of either part of the second rectangle has one interval
enclosing the entire opposite part** (`RectangleRoot.tableOrEnclosed`).
These conditions have not excluded a rectangle outright.

### An obstruction at upper points with no exit

[NoExit.lean](NoExit.lean) takes an upper point h with no blue
successor in W. Such a point has no red neighbour in L, since a
return from h to that neighbour would pass through W. Both signed
orders at h begin inside W, with every return through H
(`IndependentCut.noExitBoth`). Indeed take a neighbour of either
sign below a lower point. It belongs to W by the cut, and a return
from h through W is impossible. Apply `signedTailOfNoReturn` in
reverse.

Fix y in W with y < h. **Every sufficiently high w in W has
all its lower-side successors above y** (`IndependentCut.noExitBelow`).
For each red sign at h, choose two neighbours x of h of this sign
seeing y in the two possible red directions. Both belong to H
by independence of W and the first observation. Test all four
neighbours together with h and y. A high w has y < w and is red
to h, hence lies above both neighbours x of the matching sign.
If w < q with q in L, both x must be red to q by the cut. Thus
q cannot be red to y, as the two red triangles would force the
same sign from y to both x. Therefore y < w < q gives y < q.

Consequently **no centre p with a signed final segment in W and
all returns through L can have p < y** (`IndependentCut.noExitObstruction`).
Choose w in that segment passing the test and return w < q < p.
Then y < q < p rules out p < y.

### Order and finite tests on the separator

[CutEnds.lean](CutEnds.lean) proves that **every sufficiently late
point of W is high over any prescribed finite test**. Earlier results
only produced individual high points. This is a statement about W in
its blue order. The corresponding assertion holds at the low end by
reversing blue and swapping the sides.

First take an upper point h with no exit to W. It must be red to a
whole final segment of W (`IndependentCut.noExitFinal`). Use a lower
rectangle p → A → B → p with A in H and B in W, reversing red if
necessary. Choose a in A and an exit p < v to W. Every w in W above
v is red to a. Pick c in B above v, far enough along the signed order
that every later point of this sign is high over {h}. There is no
return c < s < p through W because s would precede v. This gives
a returning signed tail at p.

If c < w < h through W, the obstruction above forbids p < w.
Thus p is red to w. The triangle with a forces w → p, placing w
after c in the signed order. This contradicts w < h. So h has no
predecessor in W after c, and it has no exit by hypothesis.

Now suppose some test G fails arbitrarily late in W. Fix a red to a
final segment of W, available from a rectangle. One sign at a occurs
on arbitrarily late failures. In this signed order take a cutoff t
beyond which every point is high over G. Every failure of this sign
precedes every point after t. Consequently each such point has
cofinally many predecessors in W and no exit to W. Take one high
over a directed red path of length two in H. It cannot be in L,
since then its red neighbourhood would contain that path. It cannot
be in W either. This gives an upper point h contradicting the previous
paragraph (`IndependentCut.eventuallyExtreme`).

[CutSigns.lean](CutSigns.lean) applies this to **every lower point p**.
Choose v in W so no later point in W precedes p. For each red sign
at p, any occurrence above v in W rules out a return through W and
gives a whole returning tail in W. Otherwise take a signed tail high
over v and the upper path. It misses W by the choice of sign and L
by the path, hence lies in H (`IndependentCut.signedOrders`). Also a
point precedes arbitrarily high members of W exactly when it fails
to be red to a final segment (`IndependentCut.recurrence`).

### Earlier contacts and returns below a no-exit point

[NoExitMore.lean](NoExitMore.lean) considers x < y < h with x in L,
y in W and h in H having no blue successor in W.

Every red contact z of x in W has a return z < u < x inside W,
since otherwise x would have a returning tail, contradicting
`noExitObstruction`. Thus all exits from x persist along W.
Also each upper red neighbour of x is red to every separator point
above any exit from x. Otherwise `fibreTail` gives the forbidden tail
(`noExitReturn`, `noExitCross`).

Choose a red sign d from h occurring arbitrarily high in W. Every
common red neighbour of x and h of this sign at h lies in W.
Indeed it cannot be in L and an upper neighbour would be red to
a high w with label d from h, contradicting comparability. Realize
both signs at x with this same sign d at h. Take the later of their
two return points in W. Thus **for the entire lower past of y,
one sign d works at h, with both signs realized at each x below
a single separator predecessor of x** (`noExitEarlier`).

For any sufficiently high w in W and either sign at x, take q of
this sign with w < q. It cannot be upper by `noMiddle` since x < w.
It cannot be in W by persistence. Hence y < q by `noExitBelow`.
Return q < s < x. The square y < q < s < x < y forces s red to y,
so s lies in L. The square through w forces s red to w as well.
No t in W with y < t < s is possible since persistence gives x < t,
contradicting t < s < x. Thus **the second lower point on the return
supports returning tails for the signs from s to y and from s to w**,
which may coincide (`noExitSquare`).

These constraints do not establish impossibility of a no-exit point,
and the configurations requiring x need a lower predecessor of y.

### Testing a returning sign without an exit

[LateNeighbours.lean](LateNeighbours.lean) treats **every** p in L.
Fix one red sign d. For every sufficiently late w in W, there are
points q above w with label d from p, by the mixed witness requirement.
All such q belong to W if d returns and all belong to L otherwise
(`Returns.above`, `missingAbove`, `returnsIff`).

For a returning sign, take w above the cutoff t in W of the returning
tail. Then t < w < q and comparability give t < q. For a missing sign,
take w so late that no later point of W has this sign at p or precedes
p, by `signedOrders`. If q were upper, a midpoint q < s < p would
belong to W and give w < s, impossible.

For any red contact i in H the sign from p to i returns **exactly when
i precedes arbitrarily high separator points** (`upperIff`). Indeed
late points on a returning tail lie above i. Conversely, take w as above
with i < w. Then i < w < q forces i < q by comparability, excluding q
in L. Reversing the order and exchanging the sides identifies the
returning sign at i with recurrence of p at the low end.

[LateExit.lean](LateExit.lean) shows that every sufficiently late w
in W lies on w < q < v with q in L and v in W. If all lower points
have exits, use a missing sign at any rectangle. Otherwise fix p in
L without an exit. All sufficiently late w are red to p, hence on
one of its returning tails. Return w < q < p and take a neighbour
of p of the same sign as w above q. This neighbour is later than w
in that signed order and provides v.

### Which upper points can recur together?

Say a finite set K in H recurs together if its members have a common
successor in W high over any given finite test. Suppose a red edge
i → j recurs together. Choose a high w above i and j and take q as
in `lateExit`. Both i and j are red to q by the cut, so j → q → i.
By `upperIff` both signs return at q. Thus **points with both signs
returning occur in Between above every test** (`jointBetween`).

Now suppose there is a threshold beyond which no point of Between
has both signs returning. This includes the case where there are
no such points anywhere. Let K be nonempty and recur together.
Take w above K and q as before. Every member of K has the same
sign at q, since each sign seen must return. Consequently K is
independent. [JointSigns.lean](JointSigns.lean) shows that either
sign can be prescribed on K and the two choices can be made at
**adjacent lower points**.

For instance, suppose q → i for all i in K. Choose h late on the
returning tail q → h and above all of K. Take r → q with h < r.
The missing sign places r in L, and r has an exit by taking a later
point of the returning tail at q above r. Since i < h < r the cut
forces i → r for each i in K. This step can be repeated past any
further threshold, alternating the signs (`turnSign`, `jointSigns`).

[JointTypes.lean](JointTypes.lean) records the set of low returning
signs of each upper point. Upper points recurring together have
**the same set of low returning signs**. For either sign, use the
common lower point just constructed and apply `upperIff` in reverse.
The answer is the low recurrence of that single point.

For each recurrent i, the points which do not recur together with i
form a block. Indeed take a limit of red neighbourhoods of high
members w of W above i. Each point that cannot recur with i is
eventually red to w. Hence every directed red path of length two
in H contains a recurrent representative of each occurring set of
low returning signs. Such paths exist, giving at most three sets
among the four subsets of {1,2} (`pathTypes`, `threeTypes`).

[JointPath.lean](JointPath.lean) improves this to **at most two**
without an assumption on cycles. If a recurrent i has exactly one
low returning sign, say incoming, take p → i as in `jointSigns`.
The outgoing sign returns at p and the incoming sign does not.
Apply `turnSignVia` at i in reverse to obtain q in H with i → q
and q → p. Thus q is nonrecurrent by `upperIff`. It also has a
predecessor in W. By `bothAtExit` in reverse there is a red path
in H with q in the middle. Only its two endpoints can represent
types. Without a singleton type the only possibilities are the
empty and full sets (`twoTypes`).

### Five colours when a recurrent type has a sign

Now assume **on each side** that a finite threshold in Between
excludes centres with both signs returning. For H use the reverse
blue direction, so the corresponding threshold is near the low end.
Call a point a singleton if it recurs and has exactly one sign
returning at the other end. We allow either orientation of red.

[JointOpposite.lean](JointOpposite.lean) proves that **one common
sign is absent from every recurrent upper type** (`commonMissing`).
Indeed each occurring upper sign yields a lower singleton of the
opposite sign via `jointSigns` and `upperIff` in both directions.
If both signs occurred, both sides would have both singleton types
by applying this transfer twice.

Use `otherEnd` on a lower singleton to obtain a nonrecurrent p in
L in Between beyond the threshold. Take a missing sign at p, say
outgoing, and fix v → p within L using its exit. For either upper
singleton i take w arbitrarily late in W with i < w. Choose p → q
with w < q. The missing sign puts q in L, and the cut forces i,q
red. The path v → p → q must represent both lower singleton types.
In particular q recurs, so its type is opposite to i by `upperIff`
in both directions. This forces the fixed v to have the type of i,
impossible for both choices.

[JointFilter.lean](JointFilter.lean) proves **singletons of a fixed
sign recur together** (`singleJoint`). For an incoming upper singleton
i, keep the nonrecurrent q above with i → q. The construction also
gives w in W with q < w and w → i. Take q → t inside H. If t recurs
with any incoming singleton j, it too is an incoming singleton.
Take t → s with s nonrecurrent as above. The path q → t → s then
forces t to recur with i, since the points failing to recur with i
form a block. Now choose a common p → i,t in L above a separator
point later than w, by `jointSigns`. The common target i forces
w < p and the common target t forces q < p, violating the cut.
Thus neither q nor t recurs with j. The path i → q → t forces i
to recur with j, as claimed. In particular this singleton class
is independent.

[JointPalette.lean](JointPalette.lean) now gives **five colours**
if a recurrent type has any sign (`fiveOfReturn`). Suppose an
incoming upper singleton exists. Write R for all upper points
except the incoming singletons. The points of R cannot recur with
any incoming singleton, so R is a block. Add all outgoing lower
singletons to R.

* Each such p can be added individually. Transfer gives an incoming
  upper singleton j with p → j. Along the returning tail p → w
  in W we eventually have j < w by comparability. Thus every point
  in R is eventually red to w, and so is p. Apply `limitBlock`.
* Every red edge between R and an added point p points to p.
  Otherwise p → x for x in R, and `upperIff` in both directions
  makes x recurrent with incoming return. It must then be an
  incoming singleton by `commonMissing`.
* The added points are independent. A directed red path of length
  two could therefore involve at most one added point. The individual
  block tests exclude it.

This enlarged block and its dual cover both sides. Two colours for
each block and one for W suffice.

### Four colours when all recurrent types are empty

Keep the two threshold assumptions. The remaining case gives an
even stronger colouring. A recurrent point at either end has **no**
returning sign at the other end. Nonrecurrent points may still have
returns.

[JointEmpty.lean](JointEmpty.lean) proves that each side contains
a recurrent point. Otherwise the vertices of an internal directed
red path of length two would all be red to every sufficiently late
w in W, which is impossible. By `upperIff` no recurrent upper point
is red to a recurrent lower point.

Take any upper i and any low sign missing at i. Fix a recurrent
lower p. Choose w in W arbitrarily low with w < p, and take q < w
red to i in the specified sign. By `missingAbove` in reverse, q
belongs to H. The cut forces q red to p, so q is nonrecurrent
(`missingNeighbour`). This step only requires the absence of red
edges between the two recurrent sets.

For recurrent i, both signs are missing. This gives a path q → i → t
with both ends nonrecurrent. For every recurrent j in H the points
failing to recur with j form a block. Thus i recurs with j, and
`jointType` makes them nonred. In fact i precedes every sufficiently
late w in W since q and t are then both red to w (`coreStable`).
By duality and the cross restriction, **all recurrent points on
the two sides together form an independent set**.

[JointBlock.lean](JointBlock.lean) shows that **all nonrecurrent
points together form one block** whenever the two recurrent sets
are nonred across the cut. Nonrecurrent points in H alone already
form a block, since none recurs with a fixed recurrent upper point.
At each such i choose a sign absent within this block. That sign
must return at i by `missingNeighbour`. Hence any lower neighbour
of i of that sign is recurrent by the reverse `upperIff`. The sign
is therefore absent at i even in the union. Reverse the argument
for L (`outsideBlock`).

Colour the block with two colours, all recurrent points with a
third, and W with a fourth (`fourOfEmpty`). Combining the two cases
proves **five colours suffice under the two threshold assumptions**
(`fiveOfFew`).

Consequently, if six colours are needed, every independent limit
of red neighbourhoods yields a cut with centres in Between returning
in both signs beyond every finite threshold in at least one of the
two directions. The limit itself serves as W. Combine
[`Limit.partition`](LimitCut.lean) with the colouring result and
the two orders below to obtain [`coverOrBoth`](JointSix.lean).
There are also centres missing a sign beyond every threshold on
that same side by `missingTail`. The two behaviours must coexist.

### Recurrent red contacts forced by six colours

Here we drop both threshold assumptions. Write C_H for the recurrent
upper vertices, N_H for the remaining upper vertices and E_H for
those in C_H with **no** low returning sign. Use the reverse order
to define C_L, N_L and E_L. The two classes E_H and E_L cannot both
be nonempty if six colours are required.

[JointSample.lean](JointSample.lean) strengthens the limiting block A
from `coverSample`. Its complement D in H is independent and consists
of recurrent points. It is nonempty since H contains a directed red
path of length two. For any finite sample of D there is an arbitrarily
late lower p in Between missing a sign with all sampled contacts red
in the same direction. That direction returns at p. Now `turnSign`
gives a second lower point with all these contacts reversed, as far
out as desired. Thus either direction can be prescribed, with the
first point guaranteed to miss a sign. For either direction,
`upperIff` in reverse identifies the corresponding low return at
every sampled upper vertex with recurrence of the **same** lower
point. Hence D has one common set of returning signs (`uniformCover`).
If there is no red edge between C_H and C_L, both lower witnesses
are nonrecurrent, so D lies in E_H. The dual gives E_L as well.

Assume now that E_H and E_L are both nonempty, allowing red edges
between the recurrent sets. [JointBlank.lean](JointBlank.lean)
shows that the complement D above is exactly E_H.

1. No point of E_L has a red contact to C_H, by `upperIff`. Use one
   such lower point in `missingAt`. Every missing sign at an upper
   vertex is witnessed by a neighbour in N_H.
2. All N_H lie in A. A point of E_H has both signs represented in
   N_H and so cannot lie in the block A. Thus E_H is contained in D.
   Uniformity of the returning signs proves equality.
3. Each e in E_H precedes all sufficiently late members of W. Indeed,
   the two N_H neighbours above are both red to all sufficiently late
   w and their path through e cannot be red to w throughout. Thus no
   i in C_H has both signs returning. Otherwise choose w sufficiently
   late above e and i, and q in L above w. The cut forces q red to
   both e and i, so `upperIff` would make q both nonrecurrent and
   recurrent.

[JointRole.lean](JointRole.lean) and [JointFive.lean](JointFive.lean)
give a five-colouring. Use one colour for W and one for E_H together
with E_L. For each other upper point i with an N_H neighbour, use the
red sign from i to that neighbour as its colour. The sign is unique
since H outside E_H is a block. The opposite sign must return at i by
step 1. Use the same two colours on the lower side. All remaining
points have both signs returning by step 1 and are nonrecurrent by
step 3. They have no red contacts to nonrecurrent points of their own
side by definition, or to those of the other side by `upperIff`.
Give them the fifth colour.

To check the two shared sign colours, suppose i → p is a red edge
from H to L and both vertices use the outgoing colour. Reverse red
or exchange the sides as needed to reach this case. Both vertices
have incoming returns. By `upperIff`, i recurs, so its outgoing sign
cannot return and p is nonrecurrent. Take p → q with q in N_L. Choose
w arbitrarily low in W with w → i. Both p and q are then red to w,
forcing w → p by cyclicity. This contradicts i → p by common source.
This proves `fiveOfBlank` and hence `fiveOfNoCross`.

[JointRecurring.lean](JointRecurring.lean) gives the consequence
for six colours. Orient blue so E_H is empty. For the set D above
choose a returning sign d at one member. For every finite sample
of D, include that member and prescribe d on the common lower contact
from the sample. The lower point recurs by `upperIff` and has a
return of the reverse sign. This is `RecurringContacts`. The same
separator in [`coverOrBoth`](JointSix.lean) has this property in
some orientation. The orientation may differ from the one giving
cofinally many centres with both signs returning.

### A class with exactly one returning sign

The stronger conclusion [`sixSingle`](ActiveSix.lean) holds for every
independent separator with both sides nonempty in a representation
requiring six colours. On **each** side we can choose an independent
complement of a block whose members have a common missing sign.
On a side with no recurrent empty type they therefore have exactly
one returning sign. At least one side has this property by
`fiveOfBlank`. If the other side also has no recurrent empty type,
both sides have such a singleton class.

[ActiveSingle.samples](ActiveSix.lean) gives a simultaneous test.
Suppose D in H has just outgoing returns. For every finite sample
of D and every threshold there are p,q in lower Between beyond
the threshold such that

    i → p → q → i    for every sampled i.

Here p is recurrent and q is nonrecurrent. At least one of p,q
misses a returning sign. For an incoming class reverse the arrows.
Indeed [Active.pairs](JointSample.lean) retains both witnesses from
the same application of `turnSign`. Include a fixed member of D even
for an empty sample. Its two signs distinguish the recurrence of
p and q by `upperIff`.

Here is how the two choices of block interact. Call a cover
[active](JointSample.lean) when it retains two facts from the
construction of `uniformCover`. Every point outside the global
block A has a blue successor in W. Every finite sample of D = H ∖ A has
the paired contacts just described, before prescribing recurrence.
We can still require A to contain any prescribed independent family
of lower centres returning in both signs. We can also restrict the
lower contacts to a given family, provided such contacts missing a
sign are available arbitrarily late below every finite sample of
the prescribed centres (`activeOf`). Write T_L and T_H for the
centres with both signs returning on the two sides.

Suppose **every active D on the upper side consists of points of
T_H**. We will obtain five colours without any assumption on lower
types. Force D into the global block B of a lower cover. Write
E = L ∖ B. There are two possibilities.

* If for every upper A we can choose B this way with E contained
  in T_L, then T_L is independent. Indeed, given a red edge x → y
  in T_L, restrict the lower contacts in the construction of A to
  the split y < q < x. Such points occur arbitrarily late by
  `splitSign`, and none has both signs returning by `bothTrans`.
  Take i in D and one such q red to i. Then take a sufficiently
  late opposite split x < p < y. The blue square makes p red to q.
  The sign from q to i returns, so `avoidSign` makes the red signs
  at q to i and p opposite. But i,p,q all lie in B, impossible
  ([`independentOfPairing`](ActivePair.lean)). Now choose A containing
  T_L **first**, and choose B for this A. The two blocks cover
  both sides. Give each block two colours and W the fifth.
* Otherwise take A and B with D contained in B and E missing a
  sign. By uniformity B contains T_L. These hypotheses are
  [`Paired`](ActivePath.lean). In this case we prove B contains
  T_H as well, and E together with H ∖ T_H forms a block. Again
  only W needs the fifth colour.

For the second case use the following path restriction, also valid
with all red arrows reversed. Let u in C_L have just outgoing returns
and let u → j with j in T_H ∩ B. Then **h → t → u is impossible
for h,t in H with h outside T_H** ([`Paired.noPath`](ActivePath.lean)).

1. The edge t → u makes t nonrecurrent, since incoming does not
   return at u. Turn the contact u → j to get j → q → u with q in
   L above an arbitrarily high w in W and u → w. At sufficiently
   high w, t is red to w, so w → t. Thus h < w by common target.
   In particular h recurs and is red to q by the cut. Also q recurs
   by j → q, and j recurs by u → j.
2. If q → h, then q has both signs returning by its contacts with
   h,j. Force q into an upper block. It contains h,t because the
   complement is full and recurrent, contradicting q → h → t.
3. Hence h → q. Turn this contact at h to get s → h → q → s with
   s in H. The path s → h → t forces s into D. Thus q again has
   both signs returning, this time by j → q → s. But now that
   path lies in B.

Consequently every u → a with a in H forces a in T_H. Otherwise
turn at a to get a → t → u, just excluded. This is
[`Paired.target`](ActiveEdge.lean).

To see that B contains T_H, first exclude any red edge j → i with
j in D and i in T_H. Choose u in L with j → u by `sample`. It recurs
because j has both signs. Split the edge j → i in the reversed
blue order using an arbitrarily low w → j. Both i and u are blue
to w by common source. The split point a in H below w lies between
i and j in the reversed order and is red to u by the cut. Take an
opposite split v sufficiently late. As before, v,a lack a sign,
and v,a,u form a directed red path in some order with centre a.
If u had both signs, forcing it into an upper block would include
this path. Thus u has just incoming returns. The reversed path
restriction excludes u → a → v, and the reversed target result
excludes a → u. This proves [`Paired.noEdge`](ActiveEdge.lean).
Finally any point in T_H outside B has a W predecessor and lies in A.
It has both red signs represented inside H by `bothAtExit`, so one
of those neighbours belongs to D, impossible.

To finish, pick j in D. Its two lower contacts p,q given by
`late` and `turnSign` form a red cycle with j. At least one lies
in E since j lies in B. Orient red so this is u → j. Thus u has
outgoing returns, and all of E has precisely that sign. For any
v in E take a common target i in H of u and v by `sample`. The
target result puts i in T_H, hence in B. So the path restriction
and the target result apply to **every** v in E. All edges between
H ∖ T_H and E point into E, and no directed red path from H ∖ T_H
through H ∖ T_H can end in E. Since E is independent and H ∖ T_H
lies in A, their union is a block
([`Paired.block`](ActiveBlock.lean)). This proves
[`fiveOfFull`](ActiveSix.lean). Reversing blue gives the same
obstruction on the other side.

### The two singleton classes must be joined

[Theorem `sixLinked`](SingleLink.lean) strengthens this conclusion on
the **same separator**. Each side has a unique active complement
with exactly one returning sign. The two signs are opposite and a
red edge joins the complements. Here ‘singleton’ counts signs.
The classes themselves can have many members. Uniqueness concerns
the complement on its own side, since the global block may vary
elsewhere. The proof uses the following reductions.

#### Even one full complement gives five colours

Suppose one active upper complement D lies in T_H. By `fiveOfFull`
we can assume there is also an active upper complement F missing a
sign. D and F are disjoint, and **each** must meet every directed
two-edge red path in H.

Take a recurrent lower u returning only outgoing, with u → j for some
j in T_H. Every upper target of u belongs to T_H. Indeed turning at
u on j and a second target i gives j → q and i → q with q in L.
Then q recurs by j → q, so i has outgoing as well as incoming returns
([`FullTarget.all`](FullTarget.lean)).

Moreover no x in T_H has x → j. The two opposite splits of this
edge give v,a outside T_H, with a having a W predecessor and red
to u. The target property forces a → u, and the opposite split
gives v → a. Take an internal successor s of a. Then s belongs to
D by v → a → s. Only outgoing returns at a, so we can bracket
y → a with y < w < u for sufficiently low w in W. This puts y in
H by `missingAbove`, hence in F by y → a → s. The cut forces y red
to u, and recurrence of y forces u → y, contradicting the target
property ([`Mixed.noEdge`](FullSplit.lean)).

Force D into a lower active block B with E = L ∖ B.

* If E misses a sign, orient red so that some u in E points to
  a member of D. The paired contacts at each j in D force one of
  them into E, necessarily a predecessor of j. Common targets
  then give the target property above for every member of E.
  An upper target outside B would have a W predecessor and thus
  an internal red neighbour in D, contradicting the edge exclusion.
  The same path argument excludes h → a → u outside B for h,a in
  H and u in E. Hence [the two sides outside B form a second
  block](FullSmall.lean).
* If E is full, force E into an upper active block C. If its
  complement misses a sign apply the preceding case in reverse.
  Otherwise any upper i outside B and C has a red neighbour j in D.
  Orient j → i and take j → u → v → j with u,v in L by the paired
  contacts. At least one lies in E and at least one lacks a sign.
  If u belongs to E, the two splits give a directed path through
  three vertices of C, namely u and two upper points missing a
  sign. Otherwise u lacks a sign and the edge exclusion with
  arrows reversed applies.

This proves [`fiveOfOneFull`](FullFive.lean). Henceforth assume
six colours are needed. Every active complement on either side
misses a sign.

#### Uniqueness on a side

Suppose D and D′ are incoming singleton complements in H. Take
i in D outside D′. Turning at i gives i → q with q returning
outgoing, q < w₀ → i for w₀ in W, and q having a W predecessor.
Choose q → t inside H. Then t lies in D′. If t also lies in D,
choose a common lower predecessor p of i,t above a separator
point later than w₀. Common target i gives w₀ < p and common
target t gives q < p, contradicting the cut. So t is outside D.
Turning at t gives t → v with v returning outgoing, and q → t → v
misses D, again impossible ([`SignedCover.unique`](SingleUnique.lean)).

For opposite signs we need a way to force membership.
[`activeRaw`](JointSample.lean) allows prescribed tests directly
on the high separator point w of a pair w < p with p in lower
Between missing a sign. Thus if i belongs to every upper active
block, sufficiently high i < w < p with p having a W successor
forces p in T_L. Otherwise these pairs would give an active
block omitting i. Dually, if an outgoing singleton f in H points
to p in T_L, turn at f to get t → f → p → t with t < w < p
arbitrarily low. Since p lies in every lower active block, t can
be taken in T_H. An upper active block containing p contains t,
so must omit f ([`forceSingle`](SingleForce.lean)).

Suppose now D is incoming and F outgoing in H. Let R consist of
upper points outside both having a W predecessor. Every point
of R has internal red neighbours of both signs. Each such path
must meet D and F, so R is independent. In fact
[R lies in T_H](SingleResidue.lean). To see the key step, take
x in R with neighbour f in F, and take a recurrent lower p with
f → p. If the sign opposite to the contact from x to f is missing
at x, bracket it at s < w < p for sufficiently low w in W. Then
s lies in D by the path through x. Thus p → s by the cut and the
type of s, giving p both returns. Apply `forceSingle` to f,p.
The resulting t → f excludes f → x since that path would miss D.
So s → x → f. The block containing p and omitting f contains s by
type and x by independence, contrary to p → s → x. Exchanging
the two signs gives the other case.

Force R into a lower active block. Its exit property puts every
upper point outside D and F in the block. Its lower complement
can share a colour with D or F according to its missing sign.
This [gives five colours](SingleOpposite.lean), counting W and
the two colours for the block.

#### Why a link is necessary

The only other possible active complement on a side is the set
of **all** recurrent points with neither return, called blank
points. Indeed one can witness either missing sign at a blank
point by bracketing below a sufficiently low separator point
below a fixed recurrent lower point. The witnesses are red to
that lower point, so neither is blank. Their path through the
original point forces it into any blank complement
([`blankClass`](SingleClass.lean)).

Suppose all active complements on each side agree, say D in H
and E in L, with no red edge between D and E. The same bracketing
argument with a point of E witnesses every missing sign in H
outside D, and dually. [`fiveOfFixed`](FixedFive.lean) uses the
following five independent sets.

1. W.
2. D together with E.
3. On both sides, nonrecurrent points with both returns and no
   red neighbour among the nonrecurrent points on their own side.
4. Points outside the preceding sets with no incoming red edge
   from their own side off its fixed class, or from a point on
   the opposite side with both returns.
5. The corresponding set with no outgoing edge.

For coverage, a red neighbour on the same side off the fixed
class determines the direction. Force any opposite point with
both returns into the block to check consistency. If there is
no such internal neighbour, both signs return by the witnesses
above, so force the point itself into the opposite block.

For [independence across the cut](FixedRole.lean), consider
i → p with both in set 4, i in H. Both have incoming returns
by the witnesses. Thus i is recurrent and cannot have both
returns by the condition at p. If p lacks a sign, turning at p
gives i → p → q → i with i < w < q arbitrarily high. Then q has
both returns since i belongs to every upper active block. This
forces i into D by `forceSingle`, impossible. So p has both
returns and is nonrecurrent since i lacks outgoing returns.
As p escaped set 3, take p → v with v nonrecurrent in L. A
sufficiently low w → i is red to p and v. The red triangle
forces w → p, contradicting i → p. Reverse arrows for set 5.

If one side lacked a singleton complement it would have a fixed
blank class. The other side would have no recurrent blank points
by `fiveOfBlank`, hence a fixed singleton class. They cannot be
joined, so this colouring proves [`sixNeedsSingle`](FixedFive.lean).

Finally if an upper blank complement coexists with the singleton
class D, **every recurrent lower point must meet D**. Otherwise
use such a point in the bracketing argument for R above, now
taking the two complements to be D and the blank class. The
witness can belong to neither, so R again has both returns.
Force R into a lower block and share its complement's colour
with the blank class ([`fiveOfBlankBeside`](SingleBlank.lean)).
Thus either the singleton classes meet by a red edge or both
are fixed and `fiveOfFixed` applies. At the two recurrent
endpoints of that edge, `upperIff` identifies the two returning
signs with the opposite labels on the edge.

### Both returns force nonrecurrence

[Theorem `noFullCore`](FullOutside.lean) rules out **every**
recurrent point returning in both signs, even one outside all
the distinguished classes. The proof still assumes six colours
and a nonempty independent separator with both sides nonempty.

First, let an upper singleton i point in its returning direction
at p in T_L. By `forceSingle` there is a singleton complement
containing i. Take a link from this complement to the opposite
singleton complement, with upper endpoint j and lower endpoint u.
The upper class supplies a common lower contact q of i and j in
their returning direction. Apply `FullTarget.all` with the sides
exchanged, first at i to put q in T_L, then at j to put u in T_L.
This contradicts the type of u. Thus [a cross edge in the
returning direction of a singleton](SingleTransfer.lean) always
ends at a recurrent singleton of the opposite sign.

Now let p in T_L be recurrent. Every upper red neighbour t of p
is recurrent by `upperIff`, and has a return since p recurs. Hence
t belongs to T_H by the preceding paragraph. Moreover **t has no
red neighbour q in T_H**. Indeed force p into an upper block,
which already contains t and q. Thus the two signs from t to p
and q coincide. Split the edge to q using this sign at t. The
split gives a point a outside T_H with a W predecessor, below an
arbitrarily low w in W. Since p and w have the same red sign
at t, we can ensure w < p. This contradicts `eventuallyBoth` in
reverse since p belongs to every lower block
([`fullIsolated`](FullIsolated.lean)).

Finally suppose h in T_H is recurrent. Orient the upper singleton
complement D as incoming. Use `SignedCover.path` at i in D to get
i → q → t inside H with q,t outside D and outgoing returning at q.
The construction also gives q → u → i with u in L. Then u is an
outgoing singleton, so q is nonrecurrent. Choose a sufficiently
high w in W with h < w and a lower p above w having a W successor.
By `eventuallyBoth`, p belongs to T_L. The cut forces h red to p
and hence p recurrent by the two returns at h.

* We have i red to w, since i < w would make i red to p, which
  has only T_H neighbours in H. Also q is red to w by nonrecurrence.
  The path i → q → t cannot lie in the red neighbourhood of w,
  so t < w. Thus t is red to p and belongs to T_H.
* If incoming did not return at q, bracket v → q with v below a
  sufficiently low separator point below p. Then v lies in H and
  is red to p, so belongs to T_H. But v → q → t must meet D.
  Thus q too belongs to T_H, contradicting `fullIsolated` at t.

Consequently the cofinally occurring centres in
[`coverOrBoth`](JointSix.lean) are all nonrecurrent. On a red
edge joining two recurrent points across the cut, each endpoint
has exactly one return, namely the sign towards the other.

### Five colours for every independent separator

[`fiveOfSeparator`](CutFive.lean) completes the argument without
threshold assumptions. As before, assume W is independent, all three
parts are nonempty, and there is no blue edge from H to L. Suppose
six colours are needed. We will share colours between the two sides.

Let D in H and E in L be the linked singleton classes, and put
B_H = H ∖ D and B_L = L ∖ E. Both are blocks. Call a side
[regular](SingleParts.lean) if for every red edge within its block
the opposite sign returns at each recurrent endpoint. Thus for
x → y inside the block, incoming must return at x if x recurs,
and outgoing at y if y recurs.

**At least one side is regular.** Suppose L fails the condition.
At a violating endpoint, bracket the missing opposite sign above
a sufficiently high w in W. The witness p belongs to L by
`missingAbove`, and the path through the endpoint puts p in E.
For each recurrent i in H we can arrange i < w, so i is red to p.
Orient red so that E is outgoing and D incoming. Then p → i
and i is an incoming singleton. Turning at i yields i → q → p
with q in H returning outgoing, hence outside D. Thus every
recurrent i in B_H has a successor there, so it has no predecessor
there. This proves regularity of H ([`oneRegular`](SingleRegular.lean)).

Choose L regular, reversing the blue order if necessary, and orient
red as above. Let P be **all** outgoing recurrent singletons in L.
Then E is contained in P. We need P to be independent.

* Two singletons on the same side with a common red neighbour
  across the cut have the same sign to the neighbour precisely
  when their returning signs agree. This follows from `upperIff`
  by considering whether the neighbour recurs. In particular
  two of the same type recurring together cannot be red to one
  another. Choose their common neighbour beyond a common extreme
  separator point by `lateExit`.
* Two opposite singletons in B_L cannot recur together. Their
  common neighbour would give a directed two-edge red path
  through it, so it has both returns. Force it into a lower
  active block. Both singletons lie in every such block, by
  uniqueness of the signed class. This contradicts the path.
* For e in E take t → q → e in L by `signedPathOutside`. Here
  q,t belong to B_L and q is nonrecurrent. If t recurs, regularity
  makes t an incoming singleton. Thus neither q nor t can recur
  together with any p in P ∖ E. The points failing to recur
  together with p form a block by `outsideJoint`, so e must recur
  together with p. This excludes red edges between E and P ∖ E.
  Within P ∖ E any red edge contradicts regularity at its source.
  This proves [`regularFree`](SingleFree.lean).

Now put S = L ∖ P, a subset of B_L. Write K for the points of S
red to D. Split K into K₁ with both signs returning and K₀
missing a sign. Write T for the points of B_H with no successor
in B_H that are red to P. All references to successors and
predecessors in the table are to directed red edges.

| Colour | Upper points | Lower points |
| --- | --- | --- |
| 1 | Points of B_H with a successor in B_H | K₀ |
| 2 | Points of B_H with no successor in B_H, excluding T | P |
| 3 | D | Points of S with no predecessor in S, excluding K |
| 4 | T | Points of S with a predecessor in S, excluding K, together with K₁ |

Use the fifth colour for W. To check the table, observe first that
every point of S with a predecessor in S is nonrecurrent. Otherwise
regularity would put it in P. Each k in K receives i → k from
i in D, since k → i would put k in P. Thus k is nonrecurrent.
It has no nonrecurrent successor in L. Indeed at sufficiently
low w → i in W, both k and such a successor v are red to w.
The cycle through i,k,w forces k → w, contrary to k → v and v
red to w. In particular k has no successor in S
([`singleSink`](SingleSink.lean)).

The key to sharing colours is [`singleExtend`](SingleExtend.lean).
For k in K₀ we can add k to B_H and still have a block. Moreover
all recurrent upper neighbours of k lie in D. To prove this, turn
at k on i → k to get k → s → i with w → k and w < s for arbitrarily
high w in W. The point s recurs and therefore lacks a sign. On any
finite test the recurrent upper neighbours of k all point to k,
since k lacks a sign. They therefore precede w. The sample theorem
`activeRaw` gives an upper active block containing k and omitting
all these neighbours. It omits i so its complement on H is D.

Consequently any neighbour of k in B_H is nonrecurrent and receives
an edge from k by `upperIff`. It cannot have a successor in B_H.
This verifies [colour 1](SingleMove.lean). Colours 2 and 3 follow
from the definitions and independence of P and D.

Finally any h in T has h → p for some p in P. The reverse arrow
would yield a successor in B_H by turning at h. Thus h is
nonrecurrent. A nonrecurrent lower neighbour v of h must have
v → h, and neither v nor h can have both signs returning by
`upperIff`. In particular v cannot lie in K₁. Apply `singleExtend`
in reverse using p, which need only belong to P. The block B_L
can include h, so v cannot have a predecessor in S. This verifies
[colour 4](SingleShift.lean) and completes the contradiction.

### Blue connectivity after independent deletions

[`blueDiameter`](BlueDiameter.lean) gives a second consequence.
In a fixed representation requiring six colours, there is a bound
on the length of a **forward blue** path between any two points
remaining after deleting any independent set. For connectivity,
start at one point and take H to consist of all remaining points
reachable from it. If some point cannot be reached, the unreachable
set L and the deletion form an independent separator with H.
For an empty deletion, first remove a single point distinct from
both endpoints. For the bound, take an ultrapower of putative
counterexamples with distances tending to infinity. A five-colouring
would restrict to the constant sequences, so connectivity applies.
The finite length of the resulting path transfers back, a contradiction.

The same length bound holds [on finite tests](BlueTest.lean).
Given any finite F, there is a finite enlargement G such that for
every deletion independent on G, all surviving ordered pairs of F
are connected by blue paths inside G. For fixed endpoints take a
limit of putative bad deletions on growing finite sets. The limit
is independent. A bounded path avoiding it transfers to a finite
test, since membership has to agree on only the finitely many
vertices of that path. Take the union over pairs of F.

This forces [two kinds of red edges in G](BlueBoundary.lean).
If x,y belong to F and x < z < y, every blue path in G from y to x
must enter the red neighbourhood of z. Otherwise z stays below
every vertex, by the blue triangle rule. Consequently the possible
entries in G cannot be independent. There is a red edge i → j in
G completed by z, with z < h < i and z < h′ < j for some h,h′
in G. Applying the argument from the other end gives an edge
u → v in G completed by z with u < l < z and v < l′ < z for
some l,l′ in G. The edges may coincide. The same G works for
all such z, including points outside G.

### Two linear orders on centres with both returning tails

Let T consist of points with both returning signs. The conclusions
apply to all such points at once. We assume W independent and the
three parts nonempty and disjoint, with no blue edge from H to L.

[ReturnOrder.lean](ReturnOrder.lean) proves that **blue is transitive
on T**. For p in T and a sign d, take h late on its d tail and return
h < q < p. On any finite sample of T we can make q blue to every
sample point. Every sampled neighbour x of sign d at p precedes h
by comparability, hence x < q. Every sampled blue successor y of p
satisfies q < y. Thus x < q < y excludes y < x. Taking x to be
the endpoint of a supposed blue two-step path from p with a red
chord proves transitivity. The return q can be chosen in Between
above any given finite test.

Call a subset S of T a trace if on every finite sample a
point q in Between can put exactly S below it and the rest above it,
still passing any given test. An ultrafilter makes the split just
constructed into a trace containing every d-neighbour of p in T
and excluding p ([ReturnCuts.lean](ReturnCuts.lean)). Every trace
is a lower set for blue. **Its complement in T is a block.** In fact
choose q above h in W with h high over the sample. Every sampled
point above q must be red to h, since it cannot precede h.

Three traces cannot be pairwise incomparable. Choose finite samples
witnessing all the differences. Return points for two incomparable
traces are red to each other by a blue square through the two
differences. Choose q for the first trace beyond the threshold
for `threeFibres`. Then at least one red sign at q has a returning
tail. Return points for the other traces can be taken so high
that they avoid this sign at q. Indeed if t in W starts the tail
then t precedes the high separator point below the new return,
so a contact of this sign would belong to W. Thus both new points
have the same red sign at q, contradicting their red edge.
This proves `IndependentCut.traceWidth`.

[TwoChains.lean](TwoChains.lean) proves the width two case of
Dilworth's theorem. On a finite set remove a minimal element a
and colour the remainder by two chains. The elements incomparable
with a form a chain themselves. If it is nonempty with greatest
element d, recolour the entire chain to match d and give a the other
colour. Any point outside that chain other than a which is
incomparable with a member must lie above a and be incomparable
with d. Thus the recolouring works. Pass to an ultrafilter for
arbitrary sets.

Use these two chains of traces to define two strict orders. In each
order put x before y if x < y in blue or if a trace of this chain
contains x but excludes y. Transitivity follows from nesting of
traces, their lower-set property and transitivity of blue. A red
pair has traces separating it both ways, necessarily in different
chains. Thus **both orders are linear, with blue exactly where they
agree** ([IndependentCut.bothOrders](BothOrders.lean)). For each
sign at p, all neighbours of that sign in T precede p in one order,
and the final segment starting at p in that order is a block.

[MiddleOrder.lean](MiddleOrder.lean) calls x a middle point if it has
a red predecessor in each order. These two predecessors must also be
red to one another, since the two orders reverse on both edges to x.
Thus x lies in the middle of a red triangle, and every red neighbour
of x in T can be used in such a triangle. Both final segments starting
at x are blocks. Two middle points cannot be red neighbours. Otherwise
take the first in one order and extend the pair to a triple of
successive inversions using the second point's red predecessor in
the other order. This puts a triangle in a block.

The middle points therefore form a blue chain. **Along that chain
the signed neighbourhoods in T decrease by inclusion**. Suppose
x < y are middle points and z is red to y. If x < z then y and z
are in both final blocks at x. Any other red neighbour of y belongs
to at least one of those blocks, since preceding x in both orders
would put it below y. Thus only one red sign occurs at y, impossible.
Blue transitivity also excludes z < x. Hence z is red to x. Complete
the edge y,z to a triangle in T. The third vertex is likewise red to
x, so cyclicity forces the same sign from x and y to z
(`OrderPair.signedNesting`). These arguments still allow T to be empty.

### Finite tests and covers by red triangles

[CutPaletteTest.lean](CutPaletteTest.lean) transfers this bound to
finite samples. Given F there is a finite enlargement G such that every
point z outside G completing no red triangle on G has its column on F
extended by a global independent cut with nonempty red support
(`cutExtensionTest`). Otherwise take a limiting column of
counterexamples. Sample agreement on F and a finite dominating set
gives a counterexample extended by that very column.

When both blue labels occur on F, apply the bound in each orientation
to colour each blue side on F with three colours (`cutPaletteTest`).
In the six-colour case, adjoining the test from `twoExits` removes
the contact hypotheses (`catalogCutPaletteTest`). Choose F witnessing
the need for six colours. Under any choice of the two three-colourings,
at least two distinct colours occur on monochromatic red edges between
the sides (`matchingColoursTest`). Otherwise recolour the only matching
colour on one side with a fourth colour and use a fifth on the
independent red support.

[PageCover.lean](PageCover.lean) applies the cut to the whole
representation when six colours are necessary. If every point
outside a finite set completes some red edge of that set, add an
edge completed by each point inside it. These exist by the red
witness requirements. Thus failure of a finite cover gives a point
outside every test completing no edge on it. Apply `cutExtensionTest`
to the sample from `twoExits` to obtain a single independent cut
with both sides populated. This proves the alternative in
`catalogCoverOrRectangles`. The independent separator would now
give five colours by `fiveOfSeparator`, so **the finite cover is
necessary** ([`pageCoverOfSix`](SixPages.lean)).

### What a finite cover would force

[PageFinite.lean](PageFinite.lean) calls A a limit if, on every
finite test, some point outside the test has exactly the members
of A on the test as its red neighbours. A finite cover exists
exactly when no such A is independent
(`PageCover.iff_no_independent_limit`). Indeed, failure gives a
point outside each test completing no red triangle on it, and
an ultrafilter stabilizes the red contacts.

Given a cover and a limit A, there is a disjoint limit B. Each
contains both endpoints of a fixed edge from the cover. For each
finite test, infinitely many pages of the first edge form a blue
chain realizing A there. Every increasing pair has a red two-step
path whose middle completes the second edge and realizes B there.
Even the labels on the test agree within each family. This comes
from Ramsey thinning with the edges and the label profiles as
colours. A middle point cannot be red to a common neighbour
of the same sign at both endpoints. Finiteness fixes the edges
and an ultrafilter fixes B (`PageCover.iff_paired`).

[LimitCut.lean](LimitCut.lean) works in the opposite branch with
**any prescribed independent limit W**. Taking a limiting column
stabilizes the individual red and blue signs while preserving W
exactly. The column can always be approached from one fixed blue
side. Indeed, W is nonempty by finite domination. Including one
of its points in the sample prevents a realization from belonging
to W. If each of the two blue sides failed on some sample, combine
these two tests to get a contradiction (`PageCover.Limit.column`).

If the graph needed six colours, `twoExits` would ensure that both
blue sides were nonempty. This is the step that lets us apply the
five-colour theorem to any hypothetical independent limit.

### Four limits for a page cover

[PageGrid.lean](PageGrid.lean) extends the two limits of PageFinite
to four. Given a rich set, enlarge it to the first limit A and take
its disjoint partner B. On each finite test there is a red path
x → t → y with x and y realizing the same labels for A and t
realizing B. Complete both edges to red triangles x → t → z → x
and t → y → r → t. Neither z nor r can lie in the test since it
would then belong to both A and B. Take simultaneous limits C and D
of their red neighbourhoods.

The four supports in cyclic order A,C,B,D have the following property.
At any point shared by two consecutive supports the only possible
internal arrows leave the point in the first support and enter it in
the second. Indeed u in A ∩ C gives x → u → z. Each intersection
is therefore independent. No point belongs to three supports, since
a point in A meeting both C and D would have x → u → y, and likewise
at t for a point in B.

Each support contains an edge of the prescribed finite cover.
The edge of C starts outside A and ends outside B, and that of D
starts outside B and ends outside A (`PageCover.richGrid`). Thus
if A and B together contain the cover, these two edges have four
distinct endpoints, one in each consecutive intersection. The
directions are C ∩ B → A ∩ C and D ∩ A → B ∩ D. The result does
not exclude finite covers in general.

### Iterating at a limit

[PageIteration.lean](PageIteration.lean) proves `PageCover.fan`.
Assume a finite page cover. Starting from any limit A, take a disjoint
partner B and a red path x → t → y as in PageFinite. Complete the
second edge by y → u → t. The point u is blue to x because x and u
send arrows to t and x is blue to y.

Build a binary tree starting at u. Each node is red to one anchor
and blue to the other. For example if x → v and v is blue to y,
choose each child w with w → v and either y → w or w → y. These
two choices are available by the witness table. Both force w blue
to x. Reverse all arrows for the other sign at v. This allows free
choices of red sign at all later steps.

Take simultaneous limits at every node. Every finite selection of
nodes can realize its limits on a common finite test with the same
pair of anchors. The first limit meets B independently. Each limit
meets A independently, as do the unions over nodes of each fixed
sign (`Fan.oneSide`). The two unions meet A in disjoint sets
(`Fan.opposite`). Adjacent nodes have independent intersection,
disjoint from A (`Fan.independent`, `Fan.triple`). Indeed, for a tested
point red to a node and to both anchors, the sign from the point to
either anchor equals the sign from the red anchor to the node. In
a parent-child pair this would give the same sign at the tested point
for both nodes, contradicting the red edge between the nodes.

One can choose supporting edges of the given cover for the entire
tree. No node can reuse an edge inside A and adjacent nodes must use
different edges (`Fan.edges`). Edges may recur at more distant nodes,
so these restrictions do not exclude finite covers.

### Testing a cover at a blue pair

[PageEscape.lean](PageEscape.lean) chooses an arbitrary red sign
at each endpoint x,y of a blue pair. Take a common witness z for
these signs. Choose a covering edge i → j with j → z → i.
If x → z then j cannot be red to x by the common target, and
x → i is impossible by the common source. If z → x then i cannot
be red to x and j → x is impossible. The same statements apply
at y on the same edge (`PageCover.escape`).

In particular two points whose red neighbourhoods together cover
F must be red to one another. Choose both arrows into z to see
that otherwise j avoids both neighbourhoods. Thus for any limit A,
every point red to all of F outside A must belong to A. Simply
realize A on F together with the point (`PageCover.forced`). In the
special case F ⊆ A ∪ B of the four-limit construction, every
realization of A on F is red to every realization of B there.

[TwoPages.lean](TwoPages.lean) and [PageMinimum.lean](PageMinimum.lean)
show that **two pages cannot cover even one signed red neighbourhood**
(`PageCover.noTwo`). The two tails would have to be red to each other,
but either orientation leads to a missed witness. [PageCount.lean](PageCount.lean)
deduces that a cover of a nonempty representation needs **at least
six edges**, even allowing repetitions (`PageCover.Family.six`).
At equality [PageEquality.lean](PageEquality.lean) proves that all
six tails are distinct, as are the six heads. The two sets share
at most three points and those are pairwise red. Every common
target of two different tails belongs to a unique page.
[PageMatching.lean](PageMatching.lean) gives a matching at either
blue end in any finite cover. At least three edges with distinct
tails and distinct heads have pages meeting every high region at
that end. [FivePages.md](FivePages.md) gives the arguments.

### Covering the middle of a return

A return over a finite test D consists of a low point l and a high
point h joined in red, together with w satisfying h < w < l. Here
high means red to or above every point of D, and low is dual.
For any fixed finite page cover, [PageTriple.lean](PageTriple.lean)
enlarges D so that **any** pages containing l,h,w respectively have
pairwise distinct tails and pairwise distinct heads. In fact, if
each test admits a return satisfying further pointwise conditions
on the sample, one fixed triple of pages works on every test with
those conditions (`Family.recurring` in [MiddleLimits.lean](MiddleLimits.lean)).
The low and high pages of this triple persist at their respective ends.

For an edge u → v write U for the union of the two signed
neighbourhoods z → u and v → z. Their intersection is the page.
[MiddleBounds.lean](MiddleBounds.lean) gives a single finite test G
for the whole cover. Whenever the middle w of a return over G lies
on this page, **w is above all low members of U and below all high
members of U**, with both extremes measured on G. Indeed, w cannot
itself be high or low over the test of `extremeOrder`. In each signed
neighbourhood, take a threshold past which all points are high over
that test, and do the same at the low end. Include the thresholds
in G and use the linear blue order within each signed neighbourhood.

Fix either sign of the edge from l to h. At least **two pages with
distinct tails and distinct heads** occur at w on arbitrarily large
tests with that sign ([MiddleMatching.lean](MiddleMatching.lean)).
Indeed, given a tail x, take h → x high over the test and then
l low with the desired red sign to h. The middle cannot point to x
since the bounds would give w < h. Finiteness gives a recurring
middle page missing that tail. Likewise any head can be avoided.
Starting with one recurring page, avoid its tail and then avoid its
head. If neither new page differs from the first in both positions,
the two new pages differ from one another in both. The matchings
for different signs or roles may overlap.

Two further consequences use finiteness differently.

* Suppose A and B are simultaneous limits of the red neighbourhoods
  of l and h. On each finite D some return over D realizes both
  neighbourhoods exactly on D. For a fixed recurring triple, let U
  come from its middle page. **All low members of U belong to A,
  and all high members belong to B** (`Family.limitTails`). Indeed,
  for a high z in U test z as well. Then h < w < z forces z red to h
  since h is high over z. The low argument reverses blue.
* Fix a high x over G and either red direction e. There is one edge
  for which **no high member of U equals or precedes x, and no low
  member receives label e from x** (`Family.signed` in
  [MiddleSigns.lean](MiddleSigns.lean)). Take returns starting at x
  and ending at y with label e from x, choosing y low over any
  additional finite sample. Finiteness gives a fixed middle page
  working over every such sample. Now x < w < z for every high z
  in U. For low t in U include t in the sample. Then t < w < y
  forces t red to y, so t and y cannot have the same red label
  from x. The dual holds for a low x.

[MiddleTwo.lean](MiddleTwo.lean) treats any two sets S,T covering
the middles over G. Consider high points s above every possible
middle in S, and high points t above every possible middle in T.
Every return from s must use T, and every return from t must use S.
For any such middles p,q this gives **s < p < t < q < s**, with
both diagonals red. Further, every s,t pair has a common blue
successor which cannot be high, since a return from it would give
a blue triangle. A failed comparison on G thus supplies a common
red neighbour of s and t on G. The red directions across these two
high sets are determined by the label profiles on G (`Split.rows`).
Low points give a dual conclusion. These constraints apply in
particular to covers of the middles by two signed neighbourhoods.
They leave open how many pages can be needed for the middles.

### Three limiting neighbourhoods without a half-graph

These results need no assumption on the number of colours or pages.
Write N(t) for the set of red neighbours of t. A limit A can be
realized on each finite test F by a point t outside F, meaning that
N(t) and A agree on F. Write `From M A D` when t can always be
chosen in D. Every such A is a block, since a directed red path
of length two would already occur on a finite test.

[OneSidedLimit.lean](OneSidedLimit.lean) shows that an independent
limit realized arbitrarily well by high points forces a red
half-graph. The same holds for low points. In particular, if there
is no half-graph, both blue directions occur in a limiting column
with independent red support (`Limit.partitionOfNoHalf`).

For the high case, complete the realizations h to returns h < w < l.
In a limiting partition at w the upper side is exactly the independent
limit. Points above w must be red to h. Conversely a point of the
limit in another part would have a red contact in the upper side by
the missing sign in that part. Choose new low points outside the
limit and take another such partition. Across successive returns
the low to high contacts are blue. Without a half-graph,
`returnPatterns` therefore forces red high to middle contacts.
This gives arbitrarily accurate high realizations inside the new
wall. Choosing a low neighbour in a missing sign of the wall forces
it into the lower side. Since w < l, this time both w and l avoid
the limit, contradicting the same constraint on successive returns.

[ReturnSupports.lean](ReturnSupports.lean) now gives three fixed
limits A,B,C under the no-half-graph assumption. Take simultaneous
limits at the three points of a return. The sides at w give the
cover, and `noTripleContact` rules out a triple intersection.
The preceding result gives a red edge in each extreme support.
The middle support contains an edge by the finite test for pages.
The two red pairs of roles across successive returns share a role.
One choice of this role works over every finite test, since three
tests ruling out the three choices could be combined. Naming its
support A gives the following stronger conditions.

* A can always be realized in B ∩ C outside A.
* B and C can each be realized in A outside B ∪ C.

[CentreTests.lean](CentreTests.lean) shows why these locations matter.
If B can be realized in A, every sufficiently accurate fresh realization
of A lies in B. Otherwise finitely many points outside B would together
have a red neighbour for every point of A, by `dominate`. Realize B
in A on this finite list to get a contradiction. Thus contact between
limits is symmetric. Also, a finite subset of A outside B ∪ C dominates
B ∪ C in red. A realization of a limit disjoint from A on this test
must therefore be in A alone. By reciprocity, **any finite family of
limits disjoint from A has infinitely many common points in B ∩ C**,
which can themselves realize A on any prescribed test. This still
allows disjoint limits to exist.

### Recognizing a limit by positive tests

[PositiveLimits.lean](PositiveLimits.lean) proves that, without a
red half-graph, if A can be realized in D then some finite F in D
separates every x in A from every y outside A. For each such pair
some t in F is red to x and nonred to y. If no list works, repeatedly
choose an unseparated pair and then a fresh realizer separating
all pairs chosen so far. Thin the sequence so each label between
different rows depends only on the two roles and the order of the
rows. Without a half-graph the red status is symmetric in that order.
Consequently the first realizer separates the second pair, a
contradiction.

For each x in A record the subset of F red to x. A point belongs
to A exactly when its record includes one of these finitely many
records. This proves `Limit.dnf` and `countableLimits`. If A contains
an edge, all test points can even be required to complete that edge
and to realize A on any additional fixed finite sample (`From.pageTest`).

### Isolation and maximal limits

Continue to assume no red half-graph. Suppose the limits Pᵢ approximate
a set A, meaning that on each finite sample some Pᵢ agrees exactly
with A. Then **a finite list of the Pᵢ separates every point of A from
every point outside A** in the positive direction
([`Approximates.positiveTest`](LimitClosure.lean)).

If this failed, choose a pair x in A and y outside A for each finite
list on which no listed support contains x but omits y. Take an
ultrafilter containing all tails of these lists. For each fixed i,
Pᵢ typically fails to separate the chosen pair. Thus arbitrarily
accurate ordinary realizations of Pᵢ can be chosen that typically
fail too. Otherwise take a finite positive test for Pᵢ consisting
of realizations that typically separate the pair. On a common
ultrafilter set x is red to the entire test and y to none of it,
forcing x in Pᵢ and y outside it. Here each limit is nonempty and
proper by finite domination and the block property. Finally, the
ordinary realizations that typically fail can realize A too. A
finite positive test for A made of them gives the contradiction.

For an upward directed family its union is approximated by the
family. Take a member above its finite separating list. This member
must equal the union. Dually a downward directed family contains
its intersection. In particular there are no infinite strictly
increasing or decreasing chains indexed by the natural numbers.

[LimitIsolation.lean](LimitIsolation.lean) strengthens the countability
conclusion to arbitrary bases. Suppose no member of a nonempty family
is isolated by a finite sample. At each step choose another member
agreeing with the current one on the accumulated sample and on one
representative of each membership pattern on the members chosen so
far. Where the new member differs from the old one, it also differs
from the value at the representative. Add this pair of points to the
sample. A cluster point of the sequence distinguishes every such pair,
but no finite list of the sequence can do this, by considering the
step after that list.

[MaximalLimit.lean](MaximalLimit.lean) applies isolation to the
maximal limits containing a prescribed finite set E. Assume at least
one limit contains E. Every limit extends to a maximal one by the
chain result. For the isolated maximum A each negative test point x
can be excluded by requiring finitely many positive tests from A.
Otherwise every finite subset of A together with x has arbitrarily
many common red neighbours, so A could be extended to include x.
This gives a finite F in A containing E such that **every limit
containing F is contained in A**. Equivalently, x belongs to A
exactly when it has infinitely many red neighbours among the common
red neighbours of F (`infiniteDegreeTest`). For E a red edge these
common neighbours all complete the same triangle edge.

### When there are only finitely many limits

We will show that this case forces a half-graph. First we give two
consequences of finiteness alone.

* [SignedLimits.lean](SignedLimits.lean) gives a finite colouring such
  that points of the same colour have identical signed red neighbourhoods
  up to finitely many exceptions. First record membership in each limit.
  Infinitely many unsigned differences would give a limit separating
  the two points. Also record which red directions each point sees
  inside each limit containing it. If infinitely many signs differ,
  take a limit of the distinguishing points. Complete a red edge from
  the first point to a sufficiently accurate realization. Its completer
  is blue to the second point, so we can test all possible completers
  at once using the finite unsigned difference. This puts the completer
  in the limit. The recorded internal direction now forces the signs
  at the two points to agree on every sufficiently accurate realization.
* By [`cofiniteFinitePages`](FinitePages.lean), for each finite E,
  all but finitely many x have an incoming and an outgoing red edge
  with **only finitely many cyclic completers**. The other endpoint
  and all the completers avoid E. Take a distinct y agreeing with x
  on limit memberships and on all labels to E. Only a singleton
  profile can prevent this. A red edge would separate their memberships
  by [`privateEnd`](LimitCells.lean), so one can take a directed path
  x → t → y. Every completer of xt is red to x and blue to y.
  Reverse both arrows for the other sign. In particular only finitely
  many points can have no gap in either signed order, by
  [`RootRectangle.pages`](GapRoot.lean).

Write A adjacent to B if `From M A B`, meaning that vertices in B
realize A on arbitrarily large finite samples. In the absence of a
half-graph this relation on limits is symmetric.

[LimitCells.lean](LimitCells.lean) associates to A the points whose
memberships in all limits agree with the neighbours of A. These cells
can coincide. With finitely many limits and no half-graph each cell
contains every sufficiently accurate realization of its limit, and
only finitely many points belong to no cell. For x in the cell of A,
its actual red neighbourhood differs from A at finitely many points.
Otherwise a limit of the errors contradicts reciprocity. Each cell
is independent. In fact any actual red edge between two cells forces
each of the two limits to have a neighbour at each end that misses
the other limit. Take extreme neighbours of the first point of the
same sign as the given edge, so all are blue to the second point.

[FiniteStaircase.lean](FiniteStaircase.lean) uses the finite errors
to exclude the staircase xᵢ → yⱼ for i ≤ j and yⱼ → xᵢ for j < i.
Take limits A and B of the two chains. Choose yₗ in the cell of B,
then xᵢ in the cell of A testing the errors at yₗ, then yⱼ testing
the errors at xᵢ, with l < i < j. Complete xᵢ → yⱼ → t → xᵢ.
Every later x is blue to t, so t is outside A. It is therefore an
error at xᵢ, putting t in B by the test at yⱼ. But t is blue to yₗ,
so the test at xᵢ puts it back in A.

The induced subdivision in [LocalSplitters.lean](LocalSplitters.lean)
is impossible even allowing half-graphs. Any two original vertices
would have infinitely many distinguishing subdivision points, contrary
to the finite colouring above. This leaves the reversed matching as
the only local pattern when there is no half-graph. The second chain
is blue to every common signed neighbour of the original chain,
including those common before taking the subsequence.

[ThinLimits.lean](ThinLimits.lean) gives each limit A an adjacent
limit B with **disjoint supports**. Even with half-graphs, at least
one of the two directions of adjacency holds. For a finite test,
take two realizations of A agreeing on all the signed labels there.
The middle of a directed red path between them lies outside the test
and misses every point of A in the test. If such middles can always
be chosen in A, their limit works. Otherwise fix one realization
and vary the other. Infinitely many middles must occur, since the
second realization can be required to agree with A on any finite set
of previous middles outside A. Choose a limit of these middles and
use finiteness to keep the same limit as the tests grow. Without
half-graphs, two neighbours of any limit intersect. Consequently a
clique of at least three limits requires as many distinct additional
limits outside the clique (`thinNeighbours`).

[LimitCentre.lean](LimitCentre.lean) treats a low limit A adjacent
to a high limit B, assuming finitely many limits and no half-graph.
There are returns with limiting supports A, B, C centred at A, and
others with supports B, A, D centred at B. The centre is adjacent to
both leaves and the leaves are nonadjacent. The two additional limits
C and D are distinct and both miss the intersection of A and B.
The proof fixes an accurate realization of the intended leaf first.
It misses only finitely many red contacts in its support. Put the
opposite extreme beyond these exceptions to control which support
contains the middle point. In particular every low or high limit has
at least two nonadjacent neighbours.

### Separating the two ends

Still assume finitely many limits and no half-graph. In a return with
low support A, high support B and middle support C, a point belonging
only to A cannot be above a point belonging only to B. Test the two
points simultaneously. The first is below the middle and the second
is above it (`OrderedEnds`).

[EndLink.lean](EndLink.lean) proves that **no limit occurs at both
ends**. Take x in the cell of A with x → p and q → x outside A.
The two contacts exist at all but finitely many x by `finiteSide`.
Choose a high neighbour B containing x and missing q, then a return
centred at A with leaves B and C. Both leaves contain x. The middle
support C must contain q and hence cannot contain p, since C is a
block. Thus p belongs only to B. Any t with finitely many common red
neighbours with x must belong only to A, since x shares neither leaf
with t. This forces t < p whenever t and p are blue. If A also occurs
at the high end the same argument forces p < t. We can choose x so
that some edge x → t has finitely many pages by `cofiniteFinitePages`.
Then t and p are distinct and blue, giving the contradiction.

Moreover the high neighbours of **each** low limit induce a complete
bipartite graph with both parts nonempty (`EndLimit.bipartiteLink`).
Each high neighbour contains exactly one of p and q, by the two
blocks covering the outside of A. Both choices occur by taking extreme
points in the two signed orders at x. For a high neighbour containing
q take a realization h high over p and testing x,q. Then x → h, so
p < h. For any high neighbour containing p the associated middle
support contains q and misses h. The order comparison forces h into
that high neighbour. Conversely a high neighbour containing q must
miss h by the block property. Taking h in its own cell transfers both
conclusions to adjacency. The dual holds for low neighbours of a high
limit. In particular every edge between opposite ends lies in a triangle.

Finally, if A is low, then outside a finite exceptional set an actual
red edge from the cell of A to any other low cell requires adjacency
of their limits (`EndLimit.cofiniteEdges`). Otherwise its far endpoint
can play the role of p above, giving a common high neighbour. The two
nonadjacent low limits belong to the same part of its bipartite graph,
so have another common neighbour adjacent to the first. But the
intersection of adjacent supports is independent. This also applies
with the ends exchanged.

### Which red predictions can fail?

Continue with finitely many limits and no half-graph.
[LimitGraph.lean](LimitGraph.lean) embeds the graph of limits as
an induced subgraph outside any prescribed finite set. Choose each
representative in its cell, testing all the earlier representatives.
This works even when two limits have the same cell. In particular
the neighbourhood of each vertex is bipartite, by the two red signs.
The blue order between exclusive parts also transfers to the cells.
If two returns force comparisons in opposite directions between two
cells, the limits must be adjacent (`Below.opposite`).

The key observation in [CompleteCells.lean](CompleteCells.lean) works
without these two assumptions. Suppose blocks A,B,C cover the base,
A can be realized inside B, and x belongs to B and C but not A. Say
x has both red signs outside A. If x → t for some t in A and B,
then **x points to every y in A and B** (`External.saturate`).
Otherwise take x → p → y. The path excludes p from B. A contact q → x
outside A must lie in C since it cannot lie in B with x and t.
So p cannot lie in C either, putting it in A. Realize A inside B
on t,p,y. The block property in B forces the realizing point to
point to t and y. It is red to p too, impossible since p points to y.
The same argument works with signs reversed.

For a point x in the cell of A and an ordinary point y in A and B,
the cell of y supplies the initial t. Hence when A is low and B high
and the two are adjacent, **every** sufficiently accurate x of A is
red to **every** point of the cell of B. Apply the observation to
a return centred at A with the other high vertex of a triangle as
one leaf (`EndLimit.completeOpposite`).

Write m(I,J) for a chosen middle of a return centred at I with
opposite end J. Its realizations are blue to the simultaneous
realizations of I on arbitrarily large tests (`Holes`). The observation
therefore excludes adjacency of m(I,J) to either leaf of *any*
return centred at I (`Mid.disjoint` in [ReturnGraph.lean](ReturnGraph.lean)).
In particular all such middles are pairwise nonadjacent. If I is low,
every low limit missing I must see m(I,J). Otherwise it would see
only J of the three supports, so its low realizations would have
to lie above the middle cell on every blue pair. Testing a fixed
member of that cell contradicts this (`Mid.sameEnd`).

### Two or three parts at either end

[EndParts.lean](EndParts.lean) proves that the low non-neighbours
of any low limit I form an independent set. Choose adjacent high
neighbours P and J of I. The four middles

    m(I,J) — m(P,I) — m(J,I) — m(I,P)

form a walk. For instance m(P,I) misses I and J, so both covers
on the edge IJ force the two displayed edges at m(P,I).
If low U,V both miss I, they see both outer middles. Suppose U
and V are adjacent. Then U must see P or J. Otherwise U sees all
four middles, and adjoining V closes a walk of odd length in the
bipartite neighbourhood of U (`fourMiddles`).

Rename the shared high neighbour J. Choose a high neighbour H of U
adjacent to J. In the low part of the link at J, U and I have the
same colour. The triangles at J thus give H and P the same red
direction from J, so H misses P. The edge from U to V has the same
sign as that from U to J. Indeed U and V both see m(I,J), and the
two leaves at U force opposite signs by choosing representatives
with both red directions outside I (`Diagram.transfer`). The triangle
UJH gives the opposite sign to H, so H cannot see I by the same
argument. Thus H sees m(I,P) by cover. But U,V,H all see m(I,P),
forcing identical signs from U to V and H, a contradiction.

Consequently nonadjacency including equality partitions the low
limits. Four parts would give a red four-clique, while the link at
a high limit requires at least two. The dual proof covers the other
end. [EndTest.lean](EndTest.lean) transfers the upper bound of three
colours to actual points. A single finite test forces every sufficiently
low point into a low cell with both external signs. Then
`EndLimit.sameEndEdge` ensures that every actual red edge in the
region runs between different parts. This only gives a colouring
of each extreme region separately.

### Why each end needs all three parts

[ReturnSigns.lean](ReturnSigns.lean) controls directions even on
edges lying in no triangle of limits. Suppose arbitrarily accurate
realizations x of A belong to B and have a contact x → p inside B.
Any realization of B testing x,p must point to x. The same condition
in the other direction is impossible. A finite positive test for
one support gives a contradiction, as explained in
[the finite ends argument](#what-finite-ends-force).

Fix a triangle I,J,K with I and K low and J high. Let A = m(I,J)
and T = m(J,K). A misses J and K, hence sees T. If H is high and
misses I and J, it sees both A and T. The direction from H to A is
the direction from I to J. To see this, use the cover J,K,T.
At accurate realizations of J the triangle I,J,K fixes the direction
of contact with I inside K. A contact of the opposite sign outside J
must be in T. Thus J realizes an internal direction in T. Similarly
the cover I,J,A and the triangle T,H,A give an internal direction
from T in J. These must disagree, giving the assertion by cyclicity.

Now **all edges between a fixed low part and a fixed high part
have the same direction** (`Diagram.alignment`). Compare IJ and UH.
If H sees I, use the bipartite links at H and I. Otherwise apply the
previous paragraph and the triangle U,H,A, since U misses I and
therefore sees A. In particular any two adjacent low limits have
outgoing high neighbours in different parts. For J → I and I → P
with J low and P high, continue to P → R with R low. Then R → I,
so R and J are nonadjacent. Alignment prevents an outgoing high
neighbour of J from being in P's part. Thus a triangle at either end
gives one at the other ([`TriangleAt.other`](EndTriangle.lean)).

[ThreeParts.lean](ThreeParts.lean) excludes the remaining possibility
of two parts at both ends. Every low vertex sees both high parts and
conversely. Fix one part at each end. Among the chosen low part take
I with fewest neighbours in the chosen high part, and take such a
neighbour J. Form I,J,K and A,T as above. Since A sees T, it has
a high neighbour P missing T by `Cell.privateNeighbour`. As T sees
all of J's part, P is in the other part. Take Q in I's part seeing P.
Then Q sees A.

* If Q sees J, its signs to P and J must agree by `Diagram.transfer`
  for the cover I,J,A. This contradicts the triangle Q,P,J.
* Otherwise minimality gives a neighbour H of Q in J's part missing
  I. Hence H sees A and P. The four vertices H,A,P,Q would form a
  red four-clique.

Finally, realize a triangle at either end by choosing the three points
successively, each testing its predecessors and the prescribed finite
sample. Thus every extreme region contains a red triangle, attaining
the upper bound of three colours once the sample is large enough.

### Why finitely many limits force a half-graph

The three-part description leads to a contradiction. The proof in
[AscendingMiddles.lean](AscendingMiddles.lean) uses just two of the
low parts once we know how the signs work.

Fix two distinct low parts L and R, and take V in L. We want a middle
A adjacent to every low limit in L and at least one W in R. We also
need control of the relative blue order of its realizations.

**Choosing the centre.** In a diagram the sign from L to R is constant.
To change one endpoint, keep a low neighbour in the third part and
use cyclicity. Also, high neighbours of lows in L reached with a
given sign all lie in the same high part
([EndTargets.lean](EndTargets.lean)). For incoming arrows this follows
by applying `differentTargets` to the high sources. For outgoing
arrows, take outgoing high neighbours from the other two low parts.
They belong to two distinct parts, both unavailable to L.

Use the sign from L to R. For U in L let N(U) be its high neighbours
of that sign. Each N(U) is nonempty. Minimize its size subject to
N(U) ⊆ N(V), choose J in N(U), and take a return centred at U with
leaves J and A. Write d for the label from U to J. We already know
that A sees all of L. In fact for every Q in L, all sufficiently
accurate realizations x of Q lie in A and have a contact of sign d
inside A ([MinimalRow.lean](MinimalRow.lean)).

* If Q sees J, complete their edge by a high neighbour D. A contact
  of the opposite sign at x inside J is given by D. A contact of
  sign d outside U must therefore be in A by the cover and the block
  property of J.
* If Q misses J, minimality gives H in N(Q) outside N(U). It misses
  J by the high part rule and misses U by the uniform direction
  between parts. Thus H sees A. The edge from Q to H supplies the
  required internal contact, with its sign fixed by the triangle
  through A.

**Reaching the other part.** Here is the proof using finiteness of all
limits. The [private completion argument](#what-finite-ends-force)
below applies with only finitely many limits at the ends.
[ExtremeInternal.lean](ExtremeInternal.lean)
gives a low W adjacent to A where this internal contact is not forced.
To see why, suppose it were forced at all low neighbours. For a
sufficiently accurate realization a of A, take arbitrarily low x with
label d from x to a. Choose a limiting W of these x. Then W contains
a, so W sees A. At a sufficiently accurate x there is p in A with
label d from x to p. Complete the edge from x to a to a triangle
x,a,t of sign d. Now t is outside A by the block property at x. It
is one of the finitely many errors at a, so by testing those errors
at x we have t in W. This gives an internal contact of sign d at a
inside W. As a varies we can fix W by finiteness, contradicting
`Internal.opposed` on the two sides.

Thus W is outside L. In the triangle U,W,A the sign from U to W
agrees with that from U to J by `Diagram.transfer`. Hence W belongs
to R.

**The strict ascent.** For each low V fix an ordinary point f(V)
in a cell thin at V. It lies outside every support adjacent to V.
Since V sees J and A, while W sees U and A, the return can realize
A on arbitrarily large tests by points a with

    f(V) < a < f(W).

This step uses the actual middle from the return
(`sampledCentre` in [LimitCentre.lean](LimitCentre.lean)).
It works even when f(V) and f(W) are red to one another.

Choose one such transition at each low vertex of L and R, exchanging
the two parts when starting in R. All chosen middles are pairwise
nonadjacent. For two transitions from L, the middles have the same
sign at any low in L by their respective triangles with lows in R.
For transitions in opposite directions, both middles see the two
target lows, which are adjacent. An edge between the middles would
give a four-clique.

We can now select one actual middle per transition, testing all
previous choices to keep the selected points pairwise blue.
Every middle lies below its successor through their shared point
f(W). This contradicts maximality in a finite blue order
([OrderCycle.lean](OrderCycle.lean)). This proves
`catalogHalfOrInfiniteLimits`.

### Infinite groups of witnesses without a half-graph

[IsolatedRows.lean](IsolatedRows.lean) first gives infinitely many
isolated limits. Otherwise remove all the isolated ones. Relative
isolation in the remainder would give another isolated limit, since
one more test per removed limit suffices. An isolating test for P
gives an infinite set of realizations on which every fixed point
has only finitely many errors relative to P. Infinitely many errors
would supply a different limit passing the same test.

Take a cluster point A of distinct isolated limits. Choose isolated
Pᵢ agreeing with A on all previously chosen xⱼ and differing at a
new xᵢ. Thin so the xᵢ form a blue chain, A is constant on them,
and the truth of Pᵢ(xⱼ) is constant for i < j. The two off-diagonal
values agree. Indeed, a cluster point of the Pᵢ has A's value on
each xⱼ. If the other value differed, the finite list from
`Approximates.positiveTest` could never distinguish a sufficiently
late xⱼ from a point of the opposite membership in this cluster
point. Thus the matrix is a matching or its complement.

[InfiniteColumns.lean](InfiniteColumns.lean) realizes the whole
matrix simultaneously. Take a limit B of the rows xⱼ along a free
ultrafilter on the indices. For each i, B is realized inside Pᵢ
exactly when the common off-diagonal value is true. By reciprocity,
sufficiently accurate realizations of Pᵢ have this same membership
in B. Each such realization therefore has the required relation to
a large set of future rows in the ultrafilter.

Choose successively later rows satisfying all earlier witnesses.
At each stage add fresh witnesses for each selected row, testing
all rows so far and including each isolating test. Each row obtains
infinitely many witnesses converging to its own Pᵢ. Finally colour
the witnesses by their signed contact with a finite dominating set
and their label to the designated row. Thin within each group and
then among the groups. All retained witnesses belong to a single
signed red neighbourhood, so their union is blue.

### Choosing the centre with infinitely many limits

Assume there is no half-graph. A low limit A and a high limit B
are adjacent when A can be realized inside B. With finitely many
limits we could prescribe either as the centre of a return. Here
we show what can prevent that choice on an arbitrary base.

[ContactTests.lean](ContactTests.lean) gives a local form of the
earlier cell argument. For fixed limits P and Q, membership in Q
for sufficiently accurate realizations of P is equivalent to
adjacency of P and Q. In the positive case use reciprocity, and in
the negative case use the failed realization test. The same test
makes adjacency to Q constant on a neighbourhood of P in the space
of limits. Also P cannot be adjacent to itself, since the intersection
of adjacent limits is independent.

This removes the finiteness assumption from the exclusion of holes
in [CompleteCells.lean](CompleteCells.lean). In a cover by limits
A,B,C with A adjacent to both leaves, suppose D sees A and B.
There is a fixed t in A and B by the two membership tests at D.
Every sufficiently accurate realization x of A is outside A,
inside B and C, and red to t. Avoid the finitely many exceptions to
`External` at A. By `External.saturate`, x is red to every point of
the intersection of A and B, including every sufficiently accurate
realization of D. Thus A and D cannot have holes
(`Holes.excludeOfFree`).

**First fix the high point.** [AnchoredReturn.lean](AnchoredReturn.lean)
takes h high and accurate for B inside A. Hold h fixed as l tends
to the low end A. We can require the edge hl to be red by testing h.
For each such edge choose h < w < l. The middle w escapes every
finite sample since l is low. Let D be a resulting limit of w. It omits h. Every point x below h and outside A belongs to
D, since otherwise x < h < w < l < x would have the blue diagonal
xw. In particular D sees every low Q missing A and omitting h.
Take accurate low realizations of Q outside A and test h to put
them below h. Consequently if D misses A it cannot itself be low.

Now let h tend to B and take an outer limit C of these D. We can
realize all three limits A,B,C in one return on any given sample.
[CentreChoice.lean](CentreChoice.lean) shows that one of A and B
is the centre. If C saw both, the three pairs of roles across
successive returns would all be red, violating `returnPatterns`.
Once C misses an end, keep the actual middle outside that support
and apply the pattern argument of `sampledOfSupply`.

**If the low centre fails**, B is the centre, so C sees B and
misses A. Then C cannot be low ([MiddleLow.lean](MiddleLow.lean)).
A red edge in C fixes the sign at one of its endpoints for accurate
realizations of C. If C were low, choose such a low realization z
outside A, then take a return testing z. The uniform bound
`window` on return middles in this signed neighbourhood forces
z < w. But w < l < z, a contradiction.

By local constancy the approximating D can be required to see B,
miss A and miss C. Moreover h belongs to C since B sees C.
Thus **D and C differ at h**, even when they agree on an arbitrarily
large prescribed sample. This gives a nonisolated C among nonlow
limits seeing B and missing A. In particular, if all nonisolated
limits are low, the low centre is always available. The reversed
argument gives the high version
([MiddleAccumulation.lean](MiddleAccumulation.lean)).

**The witnesses can be chosen together.** For any fixed sample
choose successive hᵢ and Dᵢ with each Dᵢ agreeing with C on earlier
anchors. Each Dᵢ omits hᵢ but contains all earlier anchors. The
symmetry argument for triangular arrays gives a blue subsequence
on which Dᵢ contains every hⱼ except hᵢ
([DefectRows.lean](DefectRows.lean)).

[OrderedExceptions.lean](OrderedExceptions.lean) turns this into
an array of actual returns. After passing to a subsequence, each
anchor hᵢ has infinitely many middles wᵢₙ with the following properties.

* Each hᵢ is high over the sample and lies in A and C outside B.
* Each wᵢₙ lies in B outside A and C. It satisfies hᵢ < wᵢₙ < l
  for some l low over the sample and red to hᵢ. It is red to
  **every other anchor**.
* All middles lie in a common signed red neighbourhood, so they
  form a blue order. If i + n < j + m then wⱼₘ < wᵢₙ.

For the last assertion, include a red edge of C in the tests for
all Dᵢ. This fixes the common sign. When adding a new middle, test
every earlier middle at the new low point l. They all lie outside
A, so l is below them and the new middle is lower still. The
selection in `simultaneousOrdered` combines this requirement with
the ultrafilter test for the future anchors. The order reverses for
a failed high centre.

### What finite ends force

[`catalogEndAlternatives`](EndAlternatives.lean) leaves two possibilities
for any representation.

1. There is an infinite red half-graph.
2. There are infinitely many distinct low limits or infinitely many
   distinct high limits.

Here adjacency ignores red direction. A change of red direction
across a complete bipartite graph does not suffice for the first
alternative. To prove this result, suppose there is no red half-graph
and both ends are finite. The next arguments progressively constrain
the ends until neither possible colour cycle survives.

**Keeping the ascent proof local.** Suppose there is no half-graph,
both ends are finite and both centres can always be prescribed
([`EndSetup`](EndSetup.lean)). The interior may contain arbitrarily
many limits. We can test membership in any finite set of limits.
To choose directions consistently, [FiniteDiagram.lean](FiniteDiagram.lean)
takes an ultrafilter on the finite sets ordered by inclusion. Each
label has a limiting value. On any finite set we can realize all
these values together while avoiding the exceptional points of the
specified supports. [EndLinksOpen.lean](EndLinksOpen.lean) tests one
middle for each opposite neighbour.

**Opposing signs would force a half-graph.** Suppose points x
realizing A arbitrarily accurately have a contact x → p inside B,
and points y realizing B arbitrarily accurately have a contact
y → q inside A. By the [positive test](PositiveLimits.lean) for B,
we can fix finitely many such y so that every point of B is red to at
least one of them. Now choose x testing all those y and their q.
Each triangle forces x → y. But x → p, so p is blue to every
chosen y, contradicting p in B. The reversed signs work as well
([`Inside.opposed`](NoOpposed.lean)). This argument applies to
arbitrary limits, even away from the ends.

**A private neighbour of a triangle completion.** In the ascent
argument, suppose the low neighbours of the middle A are exactly the
part L of the source. Choose a realizing A accurately enough that it
belongs to exactly those low supports. For the sign d forced by the
minimal row, take arbitrarily low x with label d from x to a. Their
limiting support Q contains a, so Q belongs to L. Choose x accurately
enough that it lies in every low support outside L. Complete x,a to a
triangle x,a,t of sign d.

There is a low support W containing t and missing x, by applying
`privateEnd` to the edge t,x. Thus W belongs to L and **contains a as
well as t**. By finiteness we can keep W fixed for arbitrarily accurate
choices of a. This gives an internal contact of sign d in W at points
realizing A. The minimal row already forces the same sign in A at
points realizing W. The preceding argument rules this out
([PrivateCompletion.lean](PrivateCompletion.lean)).

This supplies the transition out of L. First choose the finitely many
transitions between the two low parts. Only then choose f(V), avoiding
the neighbours needed by those transitions. For each such neighbour
its positive test can be taken inside V. A middle of a red path between
two realizations of V with identical labels on all the tests misses
every tester. This supplies f(V) ([ThinPoint.lean](ThinPoint.lean)).
The strict ascent contradicts finiteness as before.

**What the exceptional array conceals.** In the third alternative,
write B for the available centre and C for the middle. One can choose
the array so that all anchors have precisely the end memberships
predicted by B, and all actual middles have those predicted by C.
The inner limits Dᵢ agree with C on adjacency to every limit at
either end. Yet Dᵢ omits its own anchor and contains all the others.

In particular every Dᵢ is **interior**. Otherwise its adjacency to B
would put its own anchor in Dᵢ. The same proof avoids any additional
finite family of limits. To arrange this, take one finite test for all
the specified contacts and include it both when choosing the anchors
and when realizing each middle
([`Accumulation.tracked`](OrderedExceptions.lean),
[`EndAccumulation.interior`](InteriorExceptions.lean)).

### Adjacent limits shared by both ends

Assume there is no red half-graph. Neither end needs to be finite.

Fix a centre A and leaf B. Two returns with these roles cannot have
opposite blue directions, even with different middles C and D.
Choose one representative x of A in B,C,D with both red signs
available outside A and both available outside B. Among its contacts
outside A, one sign lies in B and misses C. The other lies in C and
misses B. The same split holds with D in place of C, since the
direction inside B is fixed. Take p outside A in B and t outside B
with the same red sign at x as p. Both miss C and D. The pair p,t
is blue by the common sign. The two orders on the exclusive parts
would give opposite comparisons
([`Mid.noFlip`](SingleCentre.lean)).

Suppose now that A and B are adjacent and each occurs both low and
high. Assign A low and B high, then exchange them. The centre has to
change, so we get returns centred at A and B with the **same** blue
direction. Each assignment has a unique possible centre and forces
an array of exceptions
([`sharedEnds`](SingleCentre.lean),
[`sharedAccumulations`](ForcedCentre.lean)).

The two middles C and D must be adjacent. Otherwise accurate
representatives of C and D can be chosen blue to one another.
The first belongs only to A among the four supports, the second
only to B. The two orders on the exclusive parts again disagree.
Every point outside A and B lies in both C and D, and the intersection
of adjacent supports is independent. This gives a five-colouring
using two colours for each block A and B and a fifth for the remainder
([`fiveOfSharedEnds`](SharedEnds.lean)).

### How many limits must occur together at an end?

[`fourAtEachEnd`](FourEnds.lean) forces four distinct limits at
**each** end in the absence of a red half-graph. We first explain
how to get triangles with no restriction on the sizes of the ends.

**A triangle from one centre.** Take a return with centre A, opposite
leaf B and middle C. Choose a sufficiently accurate representative x
of A at its own end. It belongs to B and C. The two red directions
at x outside A must split between the two blocks B and C. Let p be
the contact in B alone. Take points y arbitrarily far out at the end
of B with the same label from x as p. They miss C, and p is blue to y.
If y missed B, the order on the exclusive parts would put y on the
wrong side of p. Their limit sees B. If no common neighbour of A
and B occurs there, we can therefore choose y outside A.

Complete y,x to a blue return with middle w. Its position forces w
into B or C by the old order. Take simultaneous limits of x,y,w.
The first is A and the second misses A. The new cover forces the
third limit to see A. Yet x,w give arbitrarily accurate nonadjacent
representatives. The saturation argument for the old cover forces
the third limit to miss both B and C, a contradiction
([`Mid.openTriangle`](SingleCentre.lean)).

**The opposite neighbours of A.** Each has a direction at A in a
diagram. If the opposite end is finite, both directions occur.
For each contact choose one triangle containing it. Include the
third vertices with the opposite end in a single finite sample.
Take extreme contacts at the representative of A in either red
direction. The limit H sees A, and the chosen triangle on AH fixes
its direction ([`Diagram.signsAtFiniteEnd`](SingleCentre.lean)).

If H misses B then its sign at A agrees with that of B. When H sees C,
its representative lies in C, so the split at x fixes the sign.
Otherwise extreme representatives of H miss both B and C. The order
of the exclusive parts forces p to belong to H. Now x and p both lie
in H, and an AH triangle fixes the sign again.

Consequently if B and H have opposite signs but miss each other, both
must have returns centred away from A. Suppose a neighbour K of A
sees B at the same end as B and H. It must miss H by the signs.
The H-centred middle sees B and K by the same-end rule. This is
impossible because the transfer rule would give the same direction
from B to A and K, contradicting the triangle ABK. Thus B and H are
isolated in this link. Every other neighbour has the opposite sign to one of them,
so the argument repeats. The entire link is either complete bipartite
or edgeless ([`Diagram.linkAlternatives`](SingleCentre.lean)).

**Propagating the choice of centre.** Suppose the high neighbours of
a low A form an edgeless link and include B → A → H. A
return centred at A would give an edge in the link, so take a
B-centred middle C on BA and an H-centred middle T on HA.
Each of B and H sees both middles by the same-end rule.

Suppose some low Q had a Q-centred return on QB with middle D.
Then Q misses H. If Q saw H, it would see B and H with the same
sign by its link.
If Q sees A this contradicts the triangles with A. If it misses A
then the links at B and H force this same sign at A as well.
Hence H sees D by the cover.

If Q misses A, then A sees D by the same-end rule. Transfer in D
forces equal signs from A to B and H. If Q sees A, then D misses
A and B, so it sees C. Transfer in C gives H to D the sign H to A,
but [`Diagram.nextSign`](ReturnSigns.lean) gives it the sign Q to B.
The triangle ABQ makes these opposite. Therefore **every mixed edge
at B is centred only at B**, and each has its own accumulation of
exceptional middles ([`EmptyLink.accumulations`](ForcedCentre.lean)).

**Choosing centres on a triangle.** Here we can drop finiteness of
the ends. Suppose we have B → A → L → B with B high and A,L low.
Assume neither A nor L can centre its mixed edge. Use the same high
representative h of B as the anchor for returns to A and L. Take
joint limits C and D of the two families of middles. Since both
centres are forced, we have covers B,A,C and B,L,D. Sufficiently
accurate representatives of B have outgoing internal red contacts in
C and L, and incoming ones in A and D.

Choose successive such anchors h < k, where < denotes the forward
blue label. At k choose a middle y approximating C, red to h and
with k < y. Complete the square by y < t < h. A blue diagonal kt
in either direction would give a cyclic blue triangle, so kt is red.
The disjointness rule for returns at B lets us choose y outside all
of A,C,L,D. If t lies outside B, the order of the exclusive parts
of both covers forces t into C and D. The red edge kt would then
have opposite directions in these two blocks.

Thus t belongs to B. The blue comparison t < h excludes t from A
and L by [`Inside.coversIntersection`](AnchorSquare.lean). For example,
a red path t → p → h is required. If t belongs to A, then inside B
the internal role of t excludes t → p. Outside B the edge p → h
excludes p from C, so p belongs to A and we have a directed red
path inside A. The argument for L reverses the red arrows.

Now t belongs to both inner limits at h by the order condition on
anchored returns. It therefore has red contacts with representatives
of C and D that belong to B. The tests for these representatives
can be fixed before choosing h. The outgoing role of B in C excludes
an outgoing role of C in B, and the incoming role of B in D excludes
an incoming role of D in B. This gives t both an incoming and an
outgoing red edge inside B, which is impossible.
Thus at least one of A,L can centre its edge to B. Both blue
orientations work ([`centreOnTriangle`](PairedAnchors.lean)).

This contradicts propagation. The B-centred return on BA gives
a low L completing a triangle, whereas propagation forbids either
low centre. Thus even for infinite ends two opposite neighbours are
adjacent exactly when their signs differ
([`Diagram.fullLink`](FullLinks.lean)). For an infinite opposite
end, one sign class might still be empty.

**Ruling out three at either end.** Suppose there are at most three
high limits. By the [mixed diamond](#forcing-a-mixed-diamond) there
is a triangle with two lows. One low A can centre its edge to the
high B, with middle C. This gives another high D seeing A and B.
Both B and D miss C. A private high neighbour P of C missing A
gives a third high limit, the only one seeing C.

The three highs form a clique. For any pair, choose a low limit
missing the third high. It sees the pair with opposite signs, so
they are adjacent by the link rule. Now the high neighbours of C
form exactly the non-neighbours of P. [`insideClass`](PrivateCompletion.lean)
gives an internal red contact x,y in P with x accurately realizing
C. Choose a high limit containing x but missing y. This yields a
second high neighbour of C, a contradiction
([`Inside.extraAtFinite`](FourEnds.lean)). The other direction
works identically, and the low end can be infinite throughout.

### Excluding a four-vertex end

Assume the high end is finite and there is no red half-graph. The
low end may be infinite. We first prove two facts that work for any
finite number of high limits.

**Every high limit has at least two high neighbours.** Write I ⇝ L
for a [simultaneous pair](#forcing-a-mixed-diamond). Given a high I,
choose a low L with I ⇝ L. There are highs P,Q with Q → L → P
because the high end is finite. Thus P → Q by the link rule.

The key step is that I has an internal contact of sign 1 in P.
If I sees L, the triangle I → L → P → I gives the contact. If I
misses L, use [`Bridge.chord`](JointChord.lean) in reverse. In general
a real edge K → A followed by a missed simultaneous pair A ⇝ H
forces H to see K. To prove this, take the return middle E of A ⇝ H.
It misses K by the sign forced inside E. A red path from the sampled
middle back to the first endpoint gives a point outside A,E,K.
If K missed H, a sufficiently extreme representative of K would
then violate the order condition on the return. The simultaneous
pair now supplies the internal contact in K.

Consequently I sees P. It misses Q, since a triangle with P and Q
would force the wrong sign in P. If I is inactive, P can centre PL
by the triangle theorem in the first case, and by the sign restriction
on a missed pair in the second. The entire argument works for either
red direction ([`EndAt.finiteContact`](FiniteNeighbours.lean)).
Applying `Inside.extraAtFinite` gives another high neighbour of I
distinct from P ([`EndAt.twoNeighbours`](FiniteNeighbours.lean)).

**A high centre has a high non-neighbour distinct from itself.**
Suppose H centres H → A with low leaf A and middle E. Complete a
missing edge between representatives of E and H by a directed red
path. At its intermediate point choose a high limit R of the
prescribed sign. Finiteness lets the representatives test all
possible R in advance. The path forces R to miss H, and E has an
internal contact of sign 1 in R. If R saw A, the link at A would
give R → A. A triangle through RA and the cover by H,A,E would
then force a conflicting internal contact of R in E. Thus R misses
A as well. Moreover, **every R → B forces B to see H or A**.
Otherwise B sees E and the triangle with R,E gives the same conflict
([`Mid.finiteCentre` and `Mid.finiteCentreContact`](FiniteCentre.lean)).

**The two possible graphs.** Suppose there are exactly four highs.
Take a mixed triangle with two highs and choose a high centre H
on it. Opening this return gives both mixed signs at H. Extend each
low neighbour in the corresponding direction to get I → H → J,
each edge on a triangle with a low. The fourth high R misses H by
the centre argument. The degree bound makes R adjacent to both I
and J ([`shortNormal`](ShortNormal.lean)).

* If I sees J, both see every other high, so neither can centre.
  Choose a low A on IH. Then H centres HA. A low avoiding H must
  see R, since I,J cannot both be the high endpoints of a mixed
  triangle. Every mixed edge at R must be centred at R. Thus R has
  both signs to lows, and we can choose R → B with B seeing I.
  Indeed the triangles on IJ give R → J, excluding J from the
  triangle on RB. Now A and B both point to I, so they miss one
  another. The centre at R forces B to miss H as well. This
  contradicts the restriction on R → B from the centre at H
  ([`ShortEnd.notDiamond`](ShortDiamond.lean)).
* If I misses J, use the internal contact construction at I with
  the sign of I → H. The neighbour P cannot be H by the triangle
  on IH, so P is R. Hence R starts an arrow to I or J on a mixed
  triangle. If R → J, both neighbours of J point to J on triangles,
  contradicting [`signsOfTriangles`](SingleCentre.lean). Thus R → I.
  Reverse the argument to get J → R
  ([`ShortEnd.closePath`](ShortPath.lean)). Pick a low on each edge
  of this directed square. Consecutive lows see one another by
  the link at their common high. For opposite edges choose a high
  centre on one of the triangles. Its only possible distinct high
  non-neighbour is the opposite high, so the restriction on arrows
  there forces the two lows to see each other. This gives a forbidden
  four-clique ([`ShortEnd.noSquare`](ShortSquare.lean)).

Reversing blue proves the same at the low end. Together with the
four-limit bound this proves [`fiveAtEachEnd`](FiveEnds.lean).

### Colouring the two ends

Continue to exclude red half-graphs. The following argument through
the period theorem works even if both ends are infinite. Assume that
every limit lies on a triangle with two vertices at the opposite
end ([`LinkedEnds`](CentredParts.lean)). Equivalently, every limit
has mixed edges of both signs. This follows if both ends are finite.
If the condition fails at I, the opposite end must be infinite,
I cannot centre any mixed edge, and the missing sign still occurs
in a simultaneous pair with a nonadjacent opposite limit
([`missingLink`](EndAlternatives.lean)).

Call a
limit **active** at its end if it has a return as centre with some
leaf at the opposite end, in the sense of [`Mid`](ReturnGraph.lean).
Every mixed edge has an active endpoint. For every limit I, choose
opposite neighbours J → I → P. They are adjacent by the link rule,
so at least one of J,P is active by the triangle theorem.

Two restrictions on adjacency are useful here.

* At an active I the non-neighbours of I at its own end form an
  independent set. This only requires both mixed signs at the two
  non-neighbours being tested ([`Mid.independentAtLinks`](CentredParts.lean)).
  In particular, finiteness of the opposite end alone suffices.
  The key case has two adjacent non-neighbours U,V and successive
  centres J,I on J → I → P. The middle at I sees both U,V. Following
  a mixed path into U and comparing the two covers forces opposite
  signs on one edge by transfer. If I centres IP, this excludes J
  centring JI, so I must centre IJ too. Reversing the arrows then
  excludes P centring PI, contradicting the triangle theorem.
* If U,I are adjacent and U → H and I → P are mixed, then H and P
  are adjacent as soon as either target is active. To see why,
  suppose H misses P and orient the diagram so U → I, interchanging
  the two pairs if needed. This target comparison works even without
  `LinkedEnds`. To extend I → P → Q, take a simultaneous pair P ⇝ Q.
  If P misses Q, the chord rule and the cover of the return on IP
  force the two return middles to be adjacent. Both U and H see
  the middle of P ⇝ Q, so the triangle with UH forces an internal
  contact there opposite to the one from the sampled pair. Thus
  P → Q is an actual edge ([`targetContinuation`](ActiveTargets.lean)).
  The triangle at P
  gives Q → I. If I and P centre these successive edges, the sign
  rule forces H to point to both middles, which are adjacent by
  their covers. Hence Q can centre QP by the triangle theorem and
  the existence of one centre per edge. Comparing this return with
  a putative centre at P now excludes the reverse choice on PI.
  Checking all continuations in both directions rules out **every**
  centre at P or H ([`inactiveTargets`](ActiveTargets.lean)).

These rules transfer triangles. For each member of a triangle
choose opposite neighbours of both signs. Two members have active
targets of the same sign. Taking that sign at the third member too
gives a triangle with at least two active vertices at the other end.
This works in both directions.

Even at an inactive I, two active non-neighbours U,V cannot be
adjacent. Otherwise choose an active target H of U, then targets
P,L of I,V in the same direction. H sees L. P is active because I
is inactive. Reversing the target comparison shows that P misses H
and L, contrary to independence at P.

In the triangle-free case, split an end by adjacency to one active
vertex. In the triangle case take two adjacent active vertices P,Q.
Use one colour for those missing P, a second for the rest missing Q,
and a third for common neighbours. The last class is independent
because four limits cannot form a clique. An active vertex and any
non-neighbour at its end have identical adjacency to every active
test vertex, by the two independence results. Thus they receive the
same colour. See [`sameTriangleStatus` and `endColours`](ActiveColours.lean).

**The direction between colours.** Consider two mixed paths of
length two, I → J → K and P → Q → R, with I and P the same colour.
The link rule gives K → I and R → P. If I,P are active, then K
and R both see I and P. An edge KR is impossible by the triangle
directions. If neither start is active, K and R must both be active
by the triangle theorem, so the same argument works. If just I is
active, J misses Q by the reversed target comparison. Now Q is
active because P is inactive. A second reversed comparison gives
the same conclusion in all cases, that K misses R
([`EndColours.twoSteps`](ColourAlignment.lean)).

In fact J and Q have the same colour. This follows directly from
the reversed target comparison if at least one start and at least
one target is active. If neither start is active, J,K are active
and K misses R, so K and R have the same colour. Apply the direct
case backwards from K,R.

The remaining case has both targets inactive and hence both starts
active. Suppose J,Q have different colours. All but at most one
colour have active representatives, so after exchanging paths we
can choose an active U of J's colour. Extend backwards to obtain
S → I → J, T → P → Q and W → V → U. Here S is active by the
triangle theorem. Comparing backwards from J and U gives I and V
the same colour. Comparing backwards again from I,V and I,P puts
W,S,T in one colour. Thus U misses Q by the two-step result. As U
is active this contradicts the choice of its colour.

Reversing all arrows gives the converse, so for either direction
there is a bijection between the two sets of colours in use.
The two bijections disagree at every colour, because opposite
neighbours with opposite signs at any vertex are adjacent. Thus
the mixed edges on the colours form a directed four-cycle or a
directed six-cycle. Lean checks the exact period of every directed
alternating walk on colours ([`MixedPath₂.period`](ColourCycle.lean)).
The proof allows missing edges between
individual limits ([`EndColours.targetIff` and
`Diagram.colourAlignment`](ColourTargets.lean)).

### Colours of simultaneous pairs

Suppose `LinkedEnds` holds. A [simultaneous pair](#forcing-a-mixed-diamond)
A ⇝ B respects the same colour order, even when the limits miss.
Choose actual mixed edges K → A → D. Both B and D see K, by the
chord rule and the link at A. In two colours this suffices to put
B and D in the same colour ([`TwoColours.joint`](JointNumbering.lean)).

In the three-colour case take the [common numbering](#a-common-numbering-of-both-ends).
Suppose A and B both have number zero. Then K has number two and
D number one. If B sees D, the triangle on B,K,D fixes B → K by
the internal direction of B in K from the missed pair. This would
give K number one. Thus B misses D. Since their numbers differ,
neither can be active. The edge AD then makes A active. Repeating
the argument with the pair and both directions reversed makes A
inactive, a contradiction ([`Bridge.differentColours`](JointNumbering.lean)).
So B differs from both A and K. It must have the number immediately
after A, modulo three ([`EndNumbering.joint`](JointNumbering.lean)).
Neither argument needs finiteness.

### Excluding the four-cycle

For the exclusion proof, assume again that both ends are finite.
Suppose both ends have just two colours. Call the low classes
X and X′ and the high classes Y and Y′. Every vertex sees some
member of each class at the other end. For I in X write S(I) for
its neighbours in Y and T(I) for its neighbours in Y′. These are
the two rows at I. The column of a high vertex consists of its
neighbours in X. Compare neighbourhoods by inclusion, always within
a fixed pair of classes. The whole argument also works with the
ends interchanged.

**Descent from a single return.** Let I in X centre a return with
leaf J in Y and middle A. All of X sees A by the same-end rule.
Every high neighbour of A therefore lies in a triangle with A and
a member of X. This lets us recover both signs from A to the high
end by taking extreme contacts. For each high class the sign to A
is fixed by the arrows between that class and X. Thus A sees some
P in Y′. The same triangles give both directions between A and X.
In particular two middles centred in X cannot be adjacent, since
they both see all of X.

For **any** such P and **every** R in X seeing P, we have
S(R) strictly contained in S(I), with J missing from S(R). Indeed,
if R saw J then P and J would be adjacent by the link rule, and
transfer in the cover I,J,A would make the two directions at R
agree. Every H in S(R) misses A, since A,R,P,H would otherwise
form a clique. As H misses J by colour, it sees I by the cover.
This proves the strict inclusion
([`Mid.shrinkRow`](TwoColourRows.lean)). In particular a minimal
row cannot centre any edge of that row. The same holds for columns.

If J cannot centre JI, we also have T(I) strictly contained in T(R).
Indeed P misses I by the triangle rule for returns. Take any H in
T(I). By the triangle on I,J,H the vertex H can centre HI. Its
middle D sees P by the same-end rule. It misses I and J, so sees
A by the cover I,J,A. Thus D misses R by the clique obstruction
on D,A,P,R. The cover H,I,D now puts H in T(R)
([`Mid.growRow`](ForcedRows.lean)).

**Comparing minimal columns.** Write X⁺ for the union of minimal
columns from Y and X⁻ for the union of minimal columns from Y′.
Take I in a minimal column J from Y and Q in a minimal column P
from Y′. Neither column can centre an edge to X, so they are disjoint
by the triangle theorem. Let A and B be the sampled middles at I
and Q on these edges.

Either A sees P or B sees J. Otherwise take representatives j,p of
J,P observing both returns. Since j misses J,A,Q,B and p misses
P,B,I,A, interpolation gives j < a < p and p < b < j, with a,b
representing A,B. The two middles are nonadjacent, so we can take
a,b blue to each other. Either direction gives a blue cyclic triangle
([`Mid.crossContact`](MiddleComparison.lean)). Applying the two row
comparisons to whichever contact exists gives

* S(Q) strictly contained in S(I), and
* T(I) strictly contained in T(Q).

These hold for every I in X⁺ and Q in X⁻
([`LeastRow.compareColumns`](ColumnComparison.lean)).

**An extra test in the interpolation.** Choose Q in X⁻ with S(Q)
minimal among those rows, and let P be a minimal Y′ column containing
Q. For any J in S(Q), every I in X⁺ sees J and misses P. Suppose I
can centre IJ with sampled middle A. Again let B be the sampled
middle at Q on QP. Now A misses P, since the descent argument applied
at Q would otherwise exclude J from S(Q).

Choose W in Y′ seeing A. Shrink the column of W to a minimal column
and choose R in it. Thus R belongs to X⁻ and sees W, so R misses
J. We claim S(R) is contained in S(Q). For an H in the difference,
H misses J by colour and misses A by the clique obstruction at R,W.
If H sees B, the growth comparison on QP gives S(Q) contained in
S(R), impossible since R misses J. Thus H misses J,A,Q,B. Its
representative can replace j in the two conflicting interpolations
above ([`Mid.dropBelow`](RowObstruction.lean)). This proves the claim.
The inclusion is strict since J is missing, contradicting minimality.

**The final edge.** Pick such a J in S(Q) that also belongs to
a minimal row from X. This is possible by shrinking S(Q) to a
minimal row among all of X. Every member of X⁺ sees J and none can
centre its edge to J. Apply exactly the same result with X and Y
interchanged. It supplies an I in X⁺ such that every member of a
minimal row from X sees I and none can centre its edge to I.
Thus **neither endpoint can centre IJ**, contradicting
[`oneCentre`](PairedAnchors.lean). This is
[`TwoColours.forceAt` and `noFourCycle`](NoFourCycle.lean).

### A common numbering of both ends

For finite ends the previous argument forces a triangle at each
end. The numbering itself only needs `LinkedEnds` and a triangle
at one end ([`endNumberingOfTriangle`](SixCycle.lean)). Number the colours
along any directed mixed walk of length six, starting at zero and
advancing modulo three. The period and target theorems show that
this assigns each end its three distinct numbers, and every mixed
arrow advances by one.

For an arrow I → K within one end, take mixed steps J → H → I.
The chord I → J gives J the desired number for K. Also J misses K.
If either J or K is active they have the same colour by the
colouring theorem. Otherwise K is inactive. Extend by K → L → R
with mixed steps. Now R must be active by the triangle theorem, and
R → K implies that R misses I. Thus R has the colour of I, again
giving K the required number. For a vertex in both ends, an incoming
arrow from the low end determines its number in both assignments.
See [`Advances.within` and `endNumbering`](SixCycle.lean).

**A restriction on the six-cycle.** Number the two ends
modulo three. Suppose low I,R have colour zero, low W has colour
one and I → W, while R misses W. Then every incoming high neighbour
P → R also sees I. Indeed R is inactive, so P centres PR with a
middle T. Now W misses P, since otherwise P would link W and R by
their opposite signs. Thus W sees T. Take a mixed step W → H.
The vertices H and P both have colour two, so H sees T. The triangle
gives T → W. Hence I misses T, since I → W. But I misses R by colour,
so the cover P,R,T forces I to see P.

Now suppose I centres I → J with middle A. If A sees W as above, it
cannot also see any such P → R, even without assuming that R misses W.
Indeed A sees R by the same-end rule. The triangles give W → A and
R → A, forcing R to miss W. The preceding result gives IP. This
puts P in contact with I,J,A simultaneously, impossible in a return.
The result holds with either choice of end and either arrow
orientation ([`EndNumbering.inheritRow` and
`Mid.noDualContact`](SixContacts.lean)).

### Excluding the six-cycle

Fix a low colour X and the two high colours Y,Z it meets. A row
records the neighbours of one low vertex in a specified high colour.
A column records the neighbours of a high vertex in X. Minimality
means inclusion-minimality among vertices of the same colour.
Every such row and column is nonempty by the mixed arrows in both
directions.

**A red path through a missing edge.** Suppose I in X centres a
return on IJ with J in Y and middle A. Take arbitrarily accurate
representatives l,a of I,A that miss each other in red. For either
red sign take a path a → z → l of that sign. A low limit R at z
with z → x for arbitrarily accurate representatives x of R must
miss I. Indeed l and x cannot be red neighbours. We can test all
low limits at l in advance. Since I is active, R has colour X and
sees A. Test the same limits at a, so that a and z both belong
to R. Finiteness gives one R for which this internal edge starting
at a occurs with arbitrary accuracy
([`Mid.insideSign`](HolePath.lean)).

Use the sign I → J, reversing all arrows if necessary. If R saw J,
a triangle on RJ and the cover I,J,A would force an internal edge
of the same sign in A starting at a representative of R. This is
forbidden by [`Inside.opposed`](NoOpposed.lean). For the same reason
every neighbour of R in Y misses A, hence sees I by the cover.
So R has a strictly smaller row than I. **A minimal row cannot
centre an edge in that row.** Also, two middles centred in X miss
each other. Otherwise their triangles with I and R would again
force the forbidden internal edge in A
([SixRows.lean](SixRows.lean)).

**Forcing one side.** Take minimal columns H in Y and P in Z
and neighbours I of H and Q of P in X. The column comparison
shows that I misses P, Q misses H, and every Y-neighbour J of Q
also sees I. Suppose I can centre IJ with middle A. We already
have returns centred at I on IH and at Q on QP, by minimality.
Write B for the latter middle. Then A misses H by disjointness
and misses P since Q sees J. Using H in place of J in the
interpolation test forces B to see H.

Return to the path a → z → l. The triangles on I → J and
Q → J → P → Q force internal edges of the chosen sign in A at I
and Q. By opposition, a can be chosen with no such outgoing edge
in I or Q, so z belongs to neither. At l there are outgoing
internal edges in A and in B, the latter from I → H inside B.
Thus z belongs to neither middle. The two covers now put z in
both J and P. Since l belongs to J, a fresh representative y of J
gives z → l → y → z. But J ← Q inside P forces the opposite sign
at y in P, a contradiction ([PathConflict.lean](PathConflict.lean)).
Therefore **only J can centre IJ** ([SixColumns.lean](SixColumns.lean)).

Finally shrink Q's row towards Y to a minimal row and choose J
in it. The preceding conclusion works for every I in a minimal
column from Y. Exchange the two ends to find such an I for which
only I can centre IJ. This contradicts existence of a centre
([`noFiniteEnds`](NoSixCycle.lean)).

### Forcing a mixed diamond

Assume there is no unsigned red half-graph. Neither end needs to be
finite. Two limits are adjacent when arbitrarily accurate representatives
of the first lie in the second support. Contact tests make this symmetric.
There is a weaker condition that is easy to arrange. Write A ⇝ B if
we can choose arbitrarily accurate representatives x of A and y of B
**together** with x → y, respecting the blue tests at opposite ends.
The choice of y may depend on x. In particular A ⇝ B alone does not
give a proof that A and B are adjacent.

Starting at any low limit, choose five successive pairs, alternating
ends. At each step take representatives of the current limit, choose
extreme red successors at the other end and take a limit of those
successors ([`EndAt.jointEdge`](ReturnBridge.lean)). The key conclusion
of [`jointChain`](MixedDiamond.lean) is that in

    A ⇝ B ⇝ C ⇝ D ⇝ E ⇝ H

some consecutive pair is adjacent, or H sees A or C. We need no
assumption that the six limits are distinct.

**Retaining a missed pair.** Suppose all seven adjacencies fail.
Give the five pairs blue return middles P,Q,R,S,T in order. For
example, a sample of the first pair has x → y and y < w < x,
where w realizes P. The supports A,B,P cover the base. Since A
misses B, both x and y belong to P on sufficiently accurate samples.
This gives opposite internal directions in P and forces P to see
both A and B. The same internal directions hold inside every common
neighbour of A and B ([`Bridge.common`](PairedBridges.lean)).
Whenever such a contact lies on a triangle, the internal direction
fixes its arrow in the diagram ([InsideArrow.lean](InsideArrow.lean)).

**Two consecutive pairs.** At B, the two opposite signs force A
and C to see one another, A to miss Q and C to miss P. The blue
order also forces P to see Q. Indeed a sample of the first return
has x outside B and Q and w outside C. If w missed Q as well,
w < x would violate the order of the exclusive parts of the second
return ([`Bridge.pair`](PairedBridges.lean)).

The pair y,w is blue. Complete it by a red path y → z → w.
The internal directions exclude z from B and P. The block Q
contains y and w, so z lies outside Q too. The two covers put z
in A and C. Take a limit Z retaining these simultaneous contacts.
This gives the directed triangles A → Z → C → A and B → P → Q → B,
with simultaneous pairs B ⇝ Z ⇝ P, where for interior limits the
symbol only records the red pair. The common-neighbour constraints
on both pairs are essential ([`Bridge.bend`](BridgePath.lean)).
Write W for the analogous bend at C.

**The last middle.** The argument in [BridgeChain.lean](BridgeChain.lean)
now uses just triangles, covers and internal directions.

* Z misses D. Otherwise B ⇝ Z inside D and C ⇝ D inside Z give
  opposing internal contacts, since D → B and Z → C. Also Z misses
  E since Z and E both point to C. Likewise W misses E and H.
* Z misses H. If H sees B, then H → D → B forces B → H, contrary
  to B ⇝ Z inside H. If H misses B, the first two covers force H
  to see P and Q. Now P → Q forces H → P, contrary to Z ⇝ P inside H.
* Thus Z sees S and T, and W sees T. The arrow S → T forces T → Z.
  If T sees B, the contact B ⇝ Z inside T forces Z → T. If T sees C,
  the triangle T → Z → C forces C → T, while C ⇝ W inside T forces
  T → C.
* So T misses B and C. It also misses D since it already sees E and S,
  and no vertex sees all three members of the fourth cover. Thus T
  sees Q and R. The two triangles on Q → R → S → T with additional
  edges QT and RT require opposite directions on RT.

This proves the existence of a mixed edge. Choose an available centre
on that edge. [`Mid.openTriangle`](SingleCentre.lean) completes a
triangle at the other end. Of the two vertices there at least one
can itself centre an edge to the original centre. Apply the same
triangle argument there to get [`mixedDiamond`](MixedDiamond.lean).
The two additional vertices cannot be adjacent, as that would make
a red clique of size four.

**Which sampled pairs can fail?** When A centres a return on AB,
every missed simultaneous pair starting at A has the sign of AB.
Its middle misses both old leaves by the missing pair of representatives
across A and the new middle. The order on the old return then forces
the new endpoint to see the old middle. The internal sign there is
fixed by a triangle on AB. Consequently every simultaneous pair at A
of the opposite sign completes a triangle on AB
([`Mid.jointTriangle`](CentredBridge.lean)).

### Edges and rows at infinite ends

Assume only that there is no red half-graph. The low and high ends
may each have infinitely many limits.

**Each end contains an edge.** Given a support C and a point x in C,
take the red direction missing at x within C. At either end we can
realize a limit by points in that direction from x. The limit contains
x and misses C. This observation gives a neighbour of the centre
at its own end in any mixed return. Indeed every limit at that end
missing the centre sees the middle, so take a limit missing the middle.
The leaf has a neighbour at its own end too. The choice of red
direction in [`Mid.leafAtPoint`](SingleCentre.lean) gives that
neighbour without needing a triangle.

Suppose instead that a low limit A has no high neighbour. Take low
representatives l of A, choose high points h with l → h, and
complete to blue returns. Taking simultaneous limits gives a high B
and middle C with A,B,C covering the base. A and B miss one another,
so both l and h belong to C on sufficiently accurate samples. Thus
A has outgoing and B incoming internal contacts in C. Repeat with
the opposite sign to obtain a high H and middle D.

Then H misses C. Otherwise the second set of samples gives A
incoming internal contacts in C as well. To see the contradiction,
take a fresh representative w of C in both A and B. Choose p outside
C with p → w. If p were in B for arbitrarily accurate w, this
would contradict the incoming internal contacts of B in C by
[`Inside.opposed`](NoOpposed.lean). Thus p belongs to A, contradicting
the incoming internal contacts of A in C by the same argument.
As H misses A and C, the first cover forces H to see B. This proves
the claim for the high end, and the other direction follows by
reversing blue ([`EndAt.returnPair` and `edgeAtEachEnd`](EndEdges.lean)).

**Nested rows stabilize.** Restrict the neighbourhoods of any
sequence of limits to any fixed set of limits. Suppose the resulting
rows decrease by inclusion. Take a limit A along an ultrafilter on
the indices containing all tails. For every column whose value
eventually settles, the value at A is that eventual value, by the
finite test for contact with the column. A single finite selection
of the rows already witnesses all these values, possibly at different
indices for different columns. Indeed take a finite positive test
for A from the sequence and realize a column while observing A and
all the selected rows. The test distinguishes that representative
from a point on the other side of A, giving the desired agreement.
After the last selected row there can be no further loss. The same
argument applies to increasing rows by taking complements. Thus
minimization in [`leastRowBelow`](ForcedRows.lean) works for arbitrary
ends ([`stabilizeRows` and `minimalRowOn`](StableRows.lean)).

### A separate test for signed low profiles

[SignedLow.lean](SignedLow.lean) and [LowReversals.lean](LowReversals.lean)
give a conditional result that does not require a prescribed centre.
Suppose both ends are finite, there is no half-graph or staircase, and
every low neighbour of a given A forces the same internal sign d
inside A. The low neighbours then form an independent set
([LockedNeighbours.lean](LockedNeighbours.lean)). One low support Q
admits infinitely many signed profiles. On a blue chain aᵢ in Q the
profile Pᵢ takes value d at aᵢ and 3 − d at every other aⱼ. Completing
these exceptional contacts forces distinct interior limits Dᵢ
containing aⱼ exactly when i = j
([`Reversals.interior`](ReversalTriangles.lean)). The finite ascent
argument above does not need this extra hypothesis on internal signs.

### Testing the tails in a finite sample

Fix a finite sample F and a rule T assigning a finite set to any pair
l,t. [`tailTest`](TailTest.lean) gives one enlargement G for all
outside points z that complete no red triangle on G and have blue
contacts on both sides in F. There are l,t in G with l < z and t
red to both l and z. All the requested points in T(l,t) later than t
in its signed order at l are red to z. Any tested midpoint from such
a point back to l lies below z. G also contains a path h < p < l
of this kind with h high over F. The proof uses a limiting column of
counterexamples (`independentLimit`), then tests all the finitely many
conclusions for the pair supplied by `signedTail` in that limit.

When six colours are required, `twoExits` supplies both blue contacts
on a fixed sample. Thus [`catalogTailTest`](TailTest.lean) needs only
the absence of a completed triangle on G. Either blue direction can
be chosen in advance.

## Contacts in three-block covers

The key to `finiteSide` is `outsideBlock`. If u belongs to a block
and y is blue to u, demand a witness v with the missing red sign at u
and either prescribed red sign at y. It must lie outside the block.
Consequently a block can contain a whole signed neighbourhood of at most
one point. Indeed, for distinct x and y, take u of the required sign at
x and blue to y. Even allowing a finite exception set E, two centres
with the same prescribed sign must differ in their labels on E. Otherwise
u cannot be exceptional, and an exceptional v would give two red-adjacent
neighbours of x of the same sign.

[Overlaps.lean](Overlaps.lean) applies this to any cover by three blocks.
No red edge can be in two blocks. Otherwise each endpoint would have
a whole signed neighbourhood in the third block, in the direction missing
at that endpoint in the first two. Outside at most three exceptional
centres, a point in two blocks sees both red signs in the exclusive part
of the remaining block.

When the blocks L, H, W satisfy the cut condition that no blue edge goes
from H to L, there are **no exceptional centres**. For L and H this follows
by taking a blue comparison with a point of the opposite class. Suppose W
contains a whole signed neighbourhood of x. Then W sees only red at x
apart from x itself, by `outsideBlock`. If x belonged to L then its
entire blue past would be in L, impossible for a block. The dual applies
to H. Thus x belongs to W, and all red edges inside W are incident to x.
This contradicts `separatorAway`.

Consequently any missing sign in one block reaches the exclusive parts
of both others. The two blue sides can share at most one vertex, since
a second shared vertex would have to be red to the first by the cut,
contradicting independence of the overlap. If the sign is missing in W,
two such contacts locate
every sufficiently low and sufficiently high neighbour of that sign.
The low ones belong to L, the high ones to H. The same pair of extremes
can be chosen across any finite collection of cuts sharing this missing
sign at x (`Partition.simultaneous`).

[Aligned.lean](Aligned.lean) transfers the absence of exceptional centres
to finite tests using the limiting column of w. The classes are the points
below w, above w and red to w. For `roleContacts`, suppose an old point x
sees one of l, h, w in red. Neighbours of x of that same sign cannot be
red to that role. Since they must occupy two classes, some are red to
each of the other two roles. In particular, if x completes the edge
between l and h, both edges from x to the extremes have alternative
completions in G. Under `PrivateTriangles`, this forces x to be the
only completion of the edge between the extremes anywhere in the network
(`privateReturn`).

## Two centres in a single rich set

A wall W is the red class of a limiting middle column. The proof first
examines what happens when the lower class does not admit nesting.
Here L and H always use the forward orientation, regardless of which
side realizes the limiting column.

### Comparing several walls

[Multiplicity.lean](Multiplicity.lean) proves `Partition.escape`.
For each x and either red direction d, infinitely many d-neighbours of
x are outside H. Take a sufficiently low point of L, then a d-neighbour
below it. The cut excludes H, and taking the low point below a finite
test keeps the neighbour outside the test. The dual holds for L.

[WallFamilies.lean](WallFamilies.lean) proves `wallUnion`. Take finitely
many cuts with only finitely many points common to all the lower classes.
For each x, infinitely many d-neighbours belong to the union of their
walls. Otherwise exclude those finitely many neighbours. The escape
result gives a d-neighbour in each lower class. Take a new d-neighbour
low over these choices and the two finite exception sets. It precedes
every chosen neighbour since they agree in sign at x. It must therefore
lie in every lower class, a contradiction.

* `finiteWalls` constructs such a family with empty common lower class.
  Start with a finite total dominating set. For each member and sign,
  take a return whose low point has that sign at the member. No point
  of that signed neighbourhood can be below the limiting middle column.
* `Frame.twoWalls` needs just two walls when nesting is absent. Choose
  a successor whose new lower class gets common neighbours in the old
  lower class. An infinite intersection of the lower classes would give
  nesting. A point of both walls must have infinite red degree in each,
  with opposite signs (`oppositeStars`). If both walls are star forests,
  two distinct shared points cannot have a common red neighbour in the
  union (`separateCentres`).

### Blue transitivity at finite-degree points

Assume there is no nesting inside L. Call a point sparse if it has
finitely many red neighbours in W. For a sparse point z and either
red sign d, choose a low point l in L of sign d at z. This is possible
by the escape argument, avoiding the finite set of wall neighbours.
Take h high with the same sign at l as z has at l. Then zh cannot
be red. Complete the return and take a limiting partition Q.

The lower classes have finite intersection since l supplies common
red neighbours for the new lower class inside the old one. Hence the
two walls together have infinitely many contacts of each sign at every
point. No sparse point can belong to Q's wall, since it would lack
one sign there. Thus z is below Q's middle, while every sparse
d-neighbour of z is above it (`Frame.separateSign`).

Now suppose three sparse points satisfy `x < y < z` and xz is red.
Use the sign of x at z. The new cut puts x above and z below, so the
two blue steps force y into the new wall. This contradiction proves
`Frame.sparseTransitive`.

### Forcing points of infinite degree

[InfiniteDegree.lean](InfiniteDegree.lean) proves `Frame.centreAbove`.
Suppose that only finitely many wall points have infinite red degree
inside W. Take a red edge py between sparse points of W. Assume every
wall point above y is sparse.

1. Choose l low in L with the sign of y at p. Then `l < y`. Include
   the finitely many centres and the wall neighbours of y in the test.
   Any wall point t below l is sparse and satisfies `t < y`.
2. Take z above y with the sign missing at l inside L. If z were in H,
   a middle point on `z < t < l` would lie in W and be red to y by
   the blue square. Hence z is in W and is sparse.
3. Take h high with the sign of z at l, forcing `z < h`. Complete
   `h < w < l`. If w were in W, sparse transitivity on `w < y < z`
   would give `w < z`, a blue cycle. Thus w is in L and h is in W.
4. In the resulting limiting partition Q, both the lower class and
   wall have only finite intersection with L. Otherwise l or w
   would supply nesting there. The point y cannot be in Q's wall
   by the two-wall argument, or in Q's upper class since h is a
   fresh wall point and y is sparse. So y is in Q's lower class.
   Repeat step 1 outside the two finite intersections. This puts
   a new point in Q's upper class below y, contradicting the cut.

Thus there must be a centre above y. When nesting is absent everywhere,
[Centres.lean](Centres.lean) reverses blue and gets one below y as well.
If a single vertex accounted for all infinite degrees, `separatorAway`
would give a red edge avoiding it. Each endpoint would have to be
both above and below that vertex. Consequently every wall has at
least two centres (`Frame.centreAway`).

If nesting does occur, any two points of its infinite inner set
already have infinite degree in the same rich set. This gives
`catalogTwoCentres` in both cases. For the finite statement
`fanOrGridTest`, take a hypothetical family of counterexamples.
An infinite star in W transfers to a finite star completed by w.
If there is no such star, nesting inside L supplies arbitrarily large
complete bipartite graphs, and l completes one of them. In both
cases richness gives infinitely many common completions.

## Two infinite sets joined entirely in red

For a limiting column of middle points w,
use the forward convention in which L lies below w and H above w.
One can force the high point of a new return into H (`Partition.highReturn`
in [Infinite.lean](Infinite.lean)). Take x in W and a missing red
sign at x in W. Take a neighbour v of that sign in H.
Choose h of the same sign at x, high over the test and v.
Then v and h are blue comparable, so `v < h`. The cut excludes h from L,
and the missing sign excludes it from W. Complete h to a return.

Apply this construction twice to get three families of returns, each
indexed by finite tests. Number their roles (h,l,w) from 0 to 8 in order.
Refine the tests so each of the first two middle points realizes its
limiting column on the test. Take a common ultrafilter extending the
filter of increasing tests. Define m[i,j] by first taking the limit of
the label to role j with the earlier point in role i fixed, then taking
the limit over that earlier point. The two orders of taking limits can
give different answers.

* Entries are nonzero. High columns exclude 4 and low columns exclude 3.
  The two choices of h above give m[3,2] = m[6,5] = 4.
* Sampling three times in order gives the triangle constraint on
  m[i,j], m[j,k], m[i,k], even for repeated indices.
* Each actual blue edge `h < w` or `w < l` forms a triangle with any
  earlier or later role, giving constraints on column and row pairs.

[NineLimits.lean](NineLimits.lean) encodes these conditions and the
assumption that no m[i,j] and m[j,i] are both red.
[NineProof.lean](NineProof.lean) refutes the assumption by reverse unit
propagation. The kernel checks 574 input clauses against their defining
rules and 467 learned clauses including the empty clause. The proof
requires no assumption on the direction of the red edge between h and l.

For the resulting i and j, take S₀ to consist of points whose limiting
label to j is m[i,j], and define T₀ dually. Any finite subset of S₀ has
a fresh common red neighbour in T₀, by taking a sufficiently late
realization of j. The reverse also holds. Alternating these two choices
gives the desired infinite sets (`bicliqueOfMutual` in
[Biclique.lean](Biclique.lean)). That file also gives an independent
proof of the weaker disjunction `catalogNestedOrBiclique` by tracking
how two successive partitions overlap outside finite sets.

### Directions on the two chains

[Directions.lean](Directions.lean) thins the two sequences simultaneously
by applying infinite Ramsey to the four labels between pairs at distinct
indices. A single repeated label within one sequence must be blue, since
three vertices would otherwise form a transitive red triangle. Take even
indices on the first side and odd indices on the second to fix how the
diagonal behaves. The two cross labels give the following possibilities.

* In `Uniform`, all edges from the first chain to the second have one red
  label.
* In `Staircase`, up to reversing red, `xᵢ → yⱼ` for i ≤ j and
  `yⱼ → xᵢ` for j < i. Inside any block the two sets of indices must
  be separated. Otherwise there is a directed red path of length two
  in the block. Hence the block meets at least one chain in only finitely
  many vertices. In particular, no two diagonal edges have a common
  cyclic completer, since every red neighbourhood is a block.

The alternatives describe the extracted sequences. They need not be
mutually exclusive for the entire network.

## Forcing disjoint edges

[Disjoint.lean](Disjoint.lean) proves `twoSideObstruction`. Suppose some
finite E meets every red edge in W. If some finite set also meets every
red edge in L, then H must contain **two distinct points with infinitely
many common red neighbours in H**. Also no finite set can meet all
the red edges of H.

Here L denotes the side that can realize the middle column on arbitrary
finite samples. Reverse blue when necessary. Write “regular” for points
outside E. Assume either that H has a finite red vertex cover, which we
can include in E, or that each pair of H points has only finitely many
common red neighbours there. The argument in fact proves `Frame.contactTest`.
Any sufficiently accurate realization of the middle column in L has a red
neighbour in L outside an arbitrary prescribed finite set.

1. Suppose isolated points of L can realize the column on every finite
   sample. By `finiteSide`, all but finitely many such points have regular
   neighbours in H of both signs. Otherwise some signed neighbourhood
   would be confined to W up to E. Choose such a point x realizing the
   column on E.
2. For each sign choose a neighbour v in H. There is a second H contact
   of the same sign. Take `v < y < x`, so y lies in W. Demand that sign
   at x and the missing sign at y inside W. The witness can lie in
   neither L nor W and differs from v.
3. Take a further realization of the column in L above x and below both
   H contacts. A neighbour u of x of that sign below this realization
   must lie in W. It precedes both contacts by the common sign.
   By testing finitely many exceptional points we can ensure u is regular
   and has both signs into regular H. Denote the analogous W point for
   the other sign by U and order the two so that `u < U`.
4. The lemma `noUpper` excludes returns `h < p < l` over arbitrarily
   large tests with both h and p in H. Otherwise take an ultrafilter
   limit. Each of h, p and l, when in H, meets only finitely many old H
   points in red in the limit. Enlarge E by those points **before**
   choosing the configuration above. On a sufficiently late test, both
   chosen regular H contacts v,V precede p and are red to l. Thus l
   is outside H, and the cut puts it in W. The opposite signs at x
   force `l < x`. Since l is regular, `l < u` and `l < U`. The two blue
   squares through p force p red to u,U, so p cannot be red to x.
   Now `p < l < x` contradicts the cut.
5. Choose h high with the sign of x at u. A regular H contact of u of
   the same sign forces h into H, and `x < h`. Choose l low with the
   sign of u at h, so `l < u`. Take `h < p < l`. By step 4 and the cut,
   p lies in W, giving `p < u < U`. For each sign at x at least one
   of the two H contacts precedes h, since h can avoid the finite set
   of common H neighbours. Blue squares force both selected contacts
   red to p, so `x < p`.
6. Choose z among u and U whose sign at x differs from the limit label
   at p. Any red neighbour of p in W must be exceptional, hence red to
   x with the other sign. The refined square lemma `sandwichAt` forces
   a red neighbour of z in W preceding x. Such a point would be regular,
   contradicting independence outside E.

Thus `Frame.orderedLower` constructs a matching in L with one endpoint of
each edge realizing a prescribed finite part of the column and lying above
both endpoints of every earlier edge. Without assumptions on the classes,
`matchingClass` gives an infinite matching in at least one of L, H and W.
Every finite selection has infinitely many common completers by richness.

## Excluding a proper three-colouring

Suppose every point has one of three colours and red edges always
join different colours. The proof proceeds by contradiction.

[Three.lean](Three.lean) proves `twoColours`. There is a finite test set such
that every return over it has the middle point w of the same colour as h or l.
To prove this, suppose returns using three colours exist over every finite
test set. Fix the colours of h, l and w as 0, 1 and 2 and the sign `l → h`.
An old point has just 22 possible rows of labels to h, l, w and its own
colour. A limiting assignment of rows to all points must respect the triangle
table and have witnesses for every required product. Five rounds of eliminating
unsupported labels leave no red edge between points red to w. This contradicts
`recurrentReturns`. Lean's kernel checks all five rounds, the initial and
final tests, and the symmetry reduction.

[Colours.lean](Colours.lean) proves `signedContact`, `colourCuts` and
`recurringCut`. Every vertex has both red signs into each other colour.
On a sufficiently large finite test, the extreme that shares w's colour
has red contacts in both other colours. The opposite extreme sees precisely
w's colour in red. For example, if h and w have colour i, then l has no
blue edge to **any** point of colour i, even outside the test set. Moreover,
l has no red neighbour among points of other colours with the same missing
blue direction. One fixed choice of i and direction gives such points
outside every finite set, with the prescribed contacts on that set.

### Simultaneous control of the extremes

[Extremes.lean](Extremes.lean) proves `uncovered` without any colouring
assumption. Some finite set escapes every union of two red neighbourhoods.
Otherwise an ultrafilter limit of pairs of neighbourhoods gives a cover by
two blocks. For a sufficiently large finite test G, call a vertex low if
each point of G is above it or red to it. Define high dually. Any low l and
high h are red to each other or satisfy `l < h`, by using an uncovered
point between them.

Now assume a proper three-colouring. On a fixed smaller test F, a pure
extreme sees exactly one colour in red, called its target. A mixed extreme
sees both other colours in red. Every red edge across the two extreme
sets joins a pure point to a mixed point of its target colour. Conversely
the missing blue direction at a pure point forces a red edge to every
opposite extreme of its target colour.

Thus the red graph across the two sets is a disjoint union of complete
bipartite components, indexed by the mixed side and its colour
(`Cut.commonClass`, `Cut.tagged`). Both sides of each component are
blue chains. Each vertex has neighbours of either sign on the opposite
side that are still extreme over any larger finite test (`Cut.persists`).

[Profiles.lean](Profiles.lean) records a pair (r,i) on a side if it has
a pure point of colour r targeting i. Up to reversing blue and permuting
the three distinct colours i, j, k, `Cut.classification` gives the following
possibilities. Each distinct target on each side counts as one component.

| Low profile | High profile | Components |
| --- | --- | --- |
| All three targets occur | Empty | 3 |
| (j,i) | (k,i), (j,k) | 3 |
| (j,i), (j,k) | (j,i), (j,k) | 4 |

For the main constraint, take a pure low x of colour r targeting i.
By `signedContact`, choose y of the third colour t with `y → x`.
Choose a high z with `y → z` using a larger test containing y.
Then x and z cannot be red, so z has colour r. If mixed, it requires a
low point targeting r. If pure, it targets t. Lean checks all 4096 pairs
of profiles against this rule, contact with each colour, and incompatibility
of pure and mixed points of the same colour on the same side.

### Blue exits into target colours

[Exits.lean](Exits.lean) chooses a cut whose pure profiles all recur
over arbitrarily large finite tests. This is possible since each profile
that fails to recur can be excluded by including one finite test.
Orient blue from the chosen side to the opposite side, writing the chosen
side as low and the opposite side as high.

For each low target i, the points outside colour i split into two blocks.

* A point **exits to i** if it is below some point of colour i. Take a low
  point targeting i and a return whose high and middle points both have
  colour i. On the test, the points below the middle are exactly colour i.
  Thus any tested point with a tested exit to i is red to the middle.
* A point with no such exit is in the **barrier**. All tested barrier
  points are red to the high point, since it has colour i.

Any finite sample of either class therefore has a common red neighbour,
which gives the block property. There is no blue edge from the barrier to
colour i, so `separator` forces a red edge inside the exit block. That
block cannot contain all of either other colour, by `signedContact` at
the endpoint of the remaining colour.

If i and j are both targets, there is no blue path of colours i, j, i.
The first two points would lie in the exit blocks for j and i respectively.
Ask for a common red neighbour with the missing sign in each block.
Its colour must be the third colour, and it has no blue exit to either i
or j. But `blueOutside` gives every point a blue exit outside its own colour.

### Eliminating the profiles

[Four.lean](Four.lean) proves `noProperThree`. In the following cases
i, j and r are distinct, with the side and names chosen separately in each.

1. Suppose all three colours are low targets. Choose a recurring pure
   point of colour r targeting j. Each point of colour i receives blue
   from such a point by including it in the test. It cannot exit to r
   by the path prohibition. Thus every point of colour i exits to j,
   contradicting the existence of a barrier point.
2. Suppose the low profiles are (j,i) and (r,j), and the only high profile
   is (r,i). Take a point z of colour r without an exit to i. It exits to j.
   Neither kind of pure low point can be red to z, by isolation in the
   barrier for i and by colour respectively. Thus low red contacts of z
   of both signs must be mixed points of colour i. These all exit to j
   via a high mixed point of colour j. This puts both signs at z in one
   block.
3. Suppose both sides have profiles (r,i) and (r,j). Choose mixed low
   points of colours i and j. Each exits to the other's colour via a
   mixed high point. A common blue predecessor w must have colour r by
   the path prohibition. It exits to both i and j. Choose low contacts
   `w → x` and `y → w`. Both are mixed and must have different colours,
   since otherwise all three points lie in one exit block. Name their
   colours i and j respectively.

   A pure high point h targeting j is above x. Apply `outsideBlock` to
   the block of points receiving blue from colour i, which contains h.
   This gives a vertex v red to h with `v → x` and no blue entrance
   from i. It has colour j and must exit to i, since every vertex has
   a blue comparison with each other colour.

   Complete `v → x → t → v`. The point t has colour r and cannot exit
   to j because of `w → x → t`. Thus it exits to i. Choose one pure low
   point p targeting j over a test containing both v and y. It exits to i
   and is red to both. Now w, y, p, v and t are in the block of exits to i.
   The edge `y → w` forces `y → p`, then `v → p`, contradicting `t → v`.

The finite obstruction follows by compactness in `finiteObstruction`.

### Directions between colour classes

[Signed.lean](Signed.lean) proves `deleteSign`. Fix a point x and delete
x and its outgoing red neighbours. Any two distinct incoming neighbours
u,v have a red path `u → z → v`. Its centre is different from x since
`v → x`. Also z and x are both outgoing neighbours of u and so are
blue-related. Thus this path survives the deletion. In any two-colouring
of the remainder, all incoming neighbours of x would share one colour.
Give x the other colour and restore its outgoing neighbours with a third
colour, contradicting `noProperThree`. Reversing red gives the other case.

In a proper four-colouring, suppose all red arrows from one class go
to a single other class. The first class is a singleton by
`confinedCentre`. Its outgoing neighbours fill the second class, since
a signed red neighbourhood is maximal independent by `redPath`. The other
two classes would now contradict `deleteSign`. Thus every class reaches
at least two other classes in each red direction (`fourTargets`).

[Arrows.lean](Arrows.lean) proves `noPairing`. If two independent sets
lack one red direction between them, their union is a block. Thus two
such pairs cannot cover the base even up to finitely many exceptions.
In a proper four-colouring, any two missing arrows between distinct
colours therefore share an endpoint. By `fourTargets`, at most one
missing arrow enters each colour and at most one leaves it. Some colour
is incident with no missing arrow (`fourHub`). This is a statement about
the classes as a whole. The endpoints may differ between arrows.

The same file gives a test for any repeated colour (`colourPaths`).
Take two distinct points x,y of that colour. For either orientation of
each relation, choose p,z with a red path through x and a blue path
through y, both from p to z. The chord must be forward blue or backward
red. This constrains the colours of p and z and rules out one pattern
on five colours (`noPentagon`), used below.

### A singleton fourth colour

[`noOffPoint`](RobustFour.lean) excludes a proper three-colouring
after the deletion of any point e. The [proof](Singleton.md) starts
by recovering both signed contacts in each other ordinary colour.
It then rules out returns using three colours via a
[kernel-checked finite calculation](OffTable.lean). In the remaining
cases a witness that could previously only have the third colour
can also equal e. The proof tracks exactly which signs force this
exception, eventually requiring incompatible contacts at e.

The result holds on one finite sample for all choices of e
simultaneously (`catalogRobustFour`). Otherwise, over increasing
finite samples choose an exceptional point and a colouring. The point
must eventually lie in the fixed finite obstruction from `catalogFour`.
An ultrafilter therefore fixes both the exception and the colour at
each point, giving a global counterexample. On this finite sample
every proper four-colouring has two disjoint edges between each pair
of colours (`fourPairMatching`). Indeed, merging the two colours
after any one deletion must still create a monochromatic edge.
Given one edge, avoid its endpoints in turn. If neither new edge
misses both endpoints then the two new edges are disjoint by
bipartiteness. In particular every colour occurs at least twice
(`twiceFour`).

### Three colours after finite deletions

Let E be a finite set of exceptional points. Call all other points
ordinary. Suppose the ordinary red graph has a proper three-colouring.
[FiniteRainbow.lean](FiniteRainbow.lean) proves that for **every** finite
test F there is an ordinary return l, h, w over F using three different
colours. Thus l and h are low and high relative to F, their edge is red,
and h < w < l. Enlarging F by previously chosen triples gives arbitrarily
many disjoint such returns.

To see this, suppose instead there is a test beyond which w shares
the colour of l or h. [FiniteColours.lean](FiniteColours.lean) shows
that only finitely many ordinary points can miss a red sign into
another ordinary colour. We can therefore enlarge E and choose tests
with enough signed contacts to detect which colours are seen in red.
[FiniteReturn.lean](FiniteReturn.lean) also finds a test forcing an
ordinary red edge with its endpoints both red to the same member
of the return. This uses `matchingClass` in a limiting frame.
Together these give a pure extreme, seeing exactly one colour in
red on the sample, and a mixed extreme, seeing both other colours.

[FiniteCuts.lean](FiniteCuts.lean) classifies the possible pairs
of source and target colours of pure extremes. We keep a test whose
profiles recur over arbitrarily large samples. For a fixed direction
and target colour, consider ordinary points of other colours with
a blue edge in that direction to the target. When the profile occurs,
these points form a [block](FiniteExits.lean). Three cases remain up
to symmetry.

* With all targets on one side, the blue edges force all six profiles
  there. A missing cyclic set of directions is [impossible](FiniteCycle.lean)
  even after finite deletions. Take two points of the same colour with
  identical labels to the exceptions, then bracket one by two neighbours
  of the same red sign at the other. [FiniteAll.lean](FiniteAll.lean)
  uses an [extension of a block](FiniteExtra.lean) to handle a common
  red neighbour that might be exceptional. Common blue successors then
  force both signs in a block.
* With [three profiles](FiniteThree.lean), almost all points in one
  colour have a prescribed blue exit. The block property and signed
  contacts then force a cyclic set of missing directions.
* With [four profiles](FiniteFour.lean), choose low mixed points of
  two colours below a representative of every pattern of blue exits
  and labels to a finite test. Their common predecessor cannot agree
  with its representative.

Compactness first gives a finite enlargement for fixed E. A further
deletion can spoil this enlargement only by hitting it. Branching on
that point and iterating gives the uniform bound in `catalogFiniteRainbow`.
The conclusion concerns colourings required to be proper only within
the surviving part of the enlargement.

### Excluding a three-colouring outside any finite set

[FiniteRows.lean](FiniteRows.lean) normalizes the three distinct colours
to 0, 1, 2 at h, l, w with l → h, allowing reversal of blue. Each vertex
has a limiting row of outgoing labels to h, l, w. In one of these three
columns, the set of vertices with a red entry has a red edge outside
every finite set. Denote the columns by a, b, c in that order.
For any finite test there is an ordinary point w of colour 2 such
that the label from each tested point x to w equals c(x).

Here is the [direct argument](CofiniteFour.lean). The triangle rules
give three facts about the columns.

* If c(x) = 4 then a(x) is red. If c(x) = 3 then b(x) is red.
  In particular every row has at least one red entry.
* An ordinary point has a blue entry in the column indexed by its
  colour.
* For any column g, if g(x) is red and the label from x to y equals
  g(x), then g(y) is blue. A red entry there would give a forbidden
  transitive red triangle.

Choose w as above testing E. As w has colour 2, c(w) is blue.
Suppose c(w) = 4, so a(w) is red. **No ordinary point x of colour 1
has a(x) red.** Otherwise use the following two witnesses.

1. Choose z with label a(x) from x and w < z. Then a(z) is blue,
   so c(z) cannot be 4. Nor can it be 3 by the blue triangle rule
   applied to z, w and column c. Thus c(z) is red. In particular
   z lies outside E, since its actual label to w is 4. The red edge
   to x excludes colour 1, and c(z) excludes colour 2. Hence z has
   colour 0.
2. Since z and w are blue-related, choose t with label c(z) from z
   and a(w) from w. Both c(t) and a(t) are blue. Again t lies outside
   E since its actual label to w is red. The red contacts to z and w
   force colour 1, so b(t) must also be blue. This is impossible.

Consequently all ordinary points of colour 1 have c red. Outside a
finite enlargement F of E, only colour 1 can have c red. Indeed, each
other colour has both red signs to ordinary points of colour 1 by
`OffFinite.signs`, contradicting the third fact for one sign. Thus
all colour 0 points outside F have b red. Apply the same argument to
b with F as the new deletion. Outside a further finite enlargement
only colour 0 can have b red. Only colour 2 could ever have a red
among ordinary points. Now each column's red set is monochromatic
outside a finite set, contradicting the required red edge. If c(w)
is 3, interchange a and b, interchange 0 and 1 and reverse the blue
direction. This proves `noOffFinite`.

[EveryFour.lean](EveryFour.lean) uses compactness on successive
complements to obtain infinitely many pairwise disjoint finite
obstructions. The first n + 1 give one finite test surviving any n
deletions. Merging any two colours of a proper four-colouring forces
an edge between those colours in every obstruction. Even on one
finite sample we can force any prescribed matching size simultaneously
for all pairs and all proper four-colourings of the sample.

[CofiniteHub.lean](CofiniteHub.lean) also applies to a four-colouring
outside a finite set. In each colour there are arbitrarily fresh points
seeing all three other colours in red. Otherwise one could recolour
that whole independent class simultaneously, giving three colours.
By `finiteSide` we can choose the same point to see at least two colours
in each direction. Consequently among ordered pairs of distinct colours,
those that lack an arrow outside some finite set have distinct sources
and distinct targets. Any two such pairs intersect by `noPairing`.
One colour therefore occurs in none of these pairs, giving the fixed
hub in `OffFour.hub`.

[FourOrder.lean](FourOrder.lean) studies a missing arrow from colour i
to colour j. Fix a set S of ordinary points of colour i agreeing on
the exceptional set. For each remaining colour a let Uₐ(x) consist of
the red neighbours of x of colour a receiving an arrow from some
member of S. Write b for the other remaining colour. For distinct
x,y in S, Uₐ(x) is a strict subset of Uₐ(y) exactly when x has an
outgoing neighbour blue to y of colour b and none of colour a.
An infinite increasing sequence of these sets gives a half-graph.
Thus without half-graphs every infinite S contains an infinite
sequence where **both colours distinguish every ordered pair**
(`Gap.bothColours`). The same argument works with all arrows reversed.

### Independent computation for two exceptional points

The general Lean proof above supersedes the following calculation.
The middle column also has a red edge avoiding any **one** point.
Thus if at most one exception has a
red entry for w, we can demand an ordinary red edge in that column.
If both do, we can demand an ordinary red edge sharing a red entry
in **some** column. This is `OffFinite.Rows.pairTarget`.

The standalone check is [pair_rainbow.cpp](pair_rainbow.cpp). Run it from this directory with

```sh
g++ -O3 -std=c++17 pair_rainbow.cpp -o /tmp/pair_rainbow
/tmp/pair_rainbow
```

As in the [one-point calculation](Singleton.md), keep all allowed
edges between rows and repeatedly remove edges lacking a required
witness or an endpoint identity loop. This leaves 12 rows. Adding
the ordinary colour, whose entry must be blue, gives 18 ordinary
types. Record for each exception whether its middle entry is red,
3 or 4 and fix the label between exceptions. Exchanging exceptions
leaves 18 cases. We allow each ordinary contact with an exception to
use any compatible row in its group. Split the types by their labels
from the two exceptions in turn, checking witnesses after each split.

Finally, for a type p, condition on a vertex of type p. Split types
by the label from that vertex and check witnesses again. If the
refined type for q and label d loses its identity loop, delete the
edge from p to q labelled d and its converse in the original graph.
Indeed, if realized, the first endpoint itself could serve as the
conditioning vertex, so the second endpoint would retain its loop.
Repeat these deletions and witness checks. All 5,256 candidate directed
edges across the 18 cases disappear. Together with the Lean reduction
this rules out three colours after two deletions by a computer-assisted
argument. The calculation does not handle arbitrary finite E.

### The six-colour case

[Chromatic.lean](Chromatic.lean) proves `representable_iff_palette`. The
remaining possibilities are representations on infinite bases of red
chromatic number four, five or six. In each case one finite sample already
requires the full number of colours, by `finitePalette`.
[`representable_iff_fiveOrPages`](SixPages.lean) adds the finite page
cover requirement to the six-colour alternative.

If six colours are necessary, fix a finite sample F requiring six.
For **any** two blocks there is a red edge of F outside both
(`outsideTwo`). Otherwise each block takes two colours and the remaining
points of F can share a fifth.

For a return `h < w < l` over F, apply this to the red neighbourhoods
of any two of l, h and w. Since every point in F is red to at least
one of the three, both endpoints are red to the remaining point.
This gives three disjoint red edges in F, each completed by just one
of the three points (`exclusiveTest`).

In particular, take a directed edge `x → y` outside both extreme
neighbourhoods. Its endpoints lie above l and below h. Every possible
return middle w must be red to both endpoints, so `y → w → x`.
Thus **all** return middles for this pair of extremes form a single
blue chain (`returnChain`).

## Symmetry and fourth-point extensions

[`Transfers`](Transfers.lean) asks whether every copy of a given ordered
triangle admits the same triples of labels to a fourth point. This is
necessary for transitivity on such triangles by label-preserving
self-maps. The proofs below distinguish copies even by this local test.

### Red forks with a fixed centre

[`catalogDistinctForks`](ForkUniformity.lean) rules out transitivity
on increasing pairs in **each signed red neighbourhood of every
point x**, even by label-preserving self-maps fixing x. In fact the
pairs differ in which fourth-point labels they admit. The two blocks
covering the blue future of x give neighbours b < h and a point
x < u < b red to h. The reverse construction gives neighbours
l < q and a point l < t < x with the same red sign at q. Transferring
t to the first pair would give b < v < x, completing a blue
four-cycle u < b < v < x < u. Its diagonal uv would be red even
though u and v have the same sign at h.

### Uniformity over blue chains alone

[`missedInterval`](TriangleTypes.lean) gives a blue chain of three
points where **one point sends no red arrow into the open blue
interval between the other two**. Rotate a directed blue four-cycle
e < d < y < z < e so y → e and z → d. A common source u of e,d
is blue-comparable with y and z. An arrow u → p with y < p < z
would force d < p < e inside the linearly ordered set of red
successors of u. Thus if all blue chains of length three have the
same extensions, at least one of the ordered extension types
(1,3,4), (3,1,4), (3,4,1) is globally absent (`uniformOmission`).

All three patterns actually occur, even with either red sign.
[ChainUniformity.lean](ChainUniformity.lean) obtains the outer two
as follows. Fix a signed red neighbourhood. The limiting red contacts
of points arbitrarily low in this order form a block A by `twoAbove`.
Its complement contains a directed red path of length two, since two
blocks cannot cover the graph. Choose p and then y < p in the order,
both below all three path vertices (`pathBeyond`). Choose x < y with
x → p. Some path vertex z is blue to x because the red neighbours of
x form a block. Then x < z, and the labels from x,y,z to p are (1,3,4).
Reverse blue for (3,4,1) (`outerExtension`).

For (3,1,4) we prove a stronger statement in
[IntervalContacts.lean](IntervalContacts.lean). Fix x and write D for
its incoming neighbourhood, C for its outgoing one. There exist
u < p < v in D and a point y with u < y < v red to p. Swapping the
two middle points chooses the red sign (`innerExtension`). The same
result holds with C and D interchanged.

Here is the argument for D. Suppose no such gap exists. Each y outside
D and different from x has a red contact p in D by a two-step witness.
It has blue contacts on both sides of y by `bracket`. If there is a
blue contact below p in D, then all points above p in D are red to y.
Indeed, blue contacts on opposite sides of p could be extended outwards
to bracket y too. The reverse holds for a contact above p. Hence every
such y is red to some initial or final segment of D.

If x → c → y, the red contacts of c and y in D are disjoint. A contact
t of c would satisfy c → t, excluding a red edge between y and t.
If every c in C had a red final segment, every y above x would have
a red initial segment, by choosing x → c → y. Then the whole blue
future of x would be a block by `limitBlock`, contradicting
`notBlockAbove`. The reverse argument also applies. Thus there are
c,a in C with only an initial and only a final red segment respectively.

Take c → p and a → p. Outside D, p would need a red segment disjoint
from both, which is impossible. Inside D, there is also a point q blue
to both c and a (`sharedBlue`). To see this, take a → y → c with y
blue to x and then y → q → x. The red triangle rule excludes red
contacts of q with either a or c. Now q < p forces a final red segment
for c, and p < q forces an initial one for a. This proves `intervalEdge`.

The three occurrences together with `uniformOmission` give
`noChainTransfer`. The occurrences can be on different chains.
Hence the argument excludes transitivity on blue chains, and leaves
the general representation problem open.

## Red contacts between the two signed neighbourhoods

### A gap near every red triangle

[IntervalEdge.lean](IntervalEdge.lean) proves `triangleInterval`. For some
root and some sign the outside point can be required to belong to
the opposite signed neighbourhood of the root. Thus there is a cyclic red
triangle x,p,y and a blue interval (u,v) containing both p and y,
where u,p,v belong to one signed neighbourhood of x.
In fact every red triangle contains a vertex at which such a gap occurs
(`IntervalEdge.someGap`). The triangle at the gap may differ from the
starting triangle.

Write C and D for the outgoing and incoming neighbourhoods of a fixed
root x, in either order. Suppose x admits no gap. Then, for each y in D,
the members of C blue to y form a convex set. Indeed, given blue
contacts u,v with u < p < v and p red to y, one can arrange u < y < v.
If y < u, use a member of C below y by `bracket`. It precedes u since
both are in C. Deal similarly with the other endpoint.

Take p in C red to y in D. All blue contacts of y in C are on one side
of p. Say they are above p. Then **all blue contacts of p in D are
below y** (`across`). Take q in D below p by `bracket`. There is t in C
blue to both q and y by `sharedBlue`. Thus p < t and q < t. If t < y,
then q < y follows since both belong to D. Otherwise take u in C below
y. We have p < u < t in C, and q is blue to both p and t. Convexity
makes q blue to u as well. Now q < p < u gives q < u, hence q < y.
Convexity in D proves the assertion for all blue contacts of p.

In particular no y in D has red contacts on both sides of a blue contact
in C. Otherwise the two red contacts have blue contacts in D on opposite
sides of y, contradicting `sharedBlue`. Thus the red contacts form a
single ray (`ray`).

Keep the same p and y, and assume now that y also admits no gap.
The **side at p is preserved on switching roots from x to y** (`along`).
Let E be the signed neighbourhood of y containing p. Take a blue contact
u of y in C, so p < u. By `bracket` take q in E above u. Since p,q both
belong to E, p < q. If q is red to x it completes the same edge as p,
so it belongs to C. This contradicts the single ray property at x since
p < u < q. Hence q is blue to x, so the blue contacts of x in E are
above p. The argument with reversed blue order is identical.

If all three vertices of a cyclic red triangle admit no gap, switch the
two neighbourhoods at a vertex and then switch roots while keeping
the same page. Repeat three times around the triangle. Each first switch
reverses the side and each second switch preserves it, so the initial
side would equal its opposite. This proves the claim.

### A half-graph in the absence of a gap

[`catalogGapOrHalf`](GapOrHalf.lean) fixes **both** the root x and
the choice of which signed neighbourhood to call C. Suppose there
is no gap in C witnessed by a point of D. For each y in D, let I(y)
be its set of blue contacts in C. These intervals intersect pairwise
by `sharedBlue`, so every finite collection has a common point
(`IntervalEdge.helly`). To add another interval I(y) when the previous
common point p is outside it, take a point of I(y) in each of the old
intervals. All these choices lie on the same side of p. The nearest
choice to p lies in all the old intervals by convexity.

Choose pᵢ in C blue to every earlier qⱼ, and qᵢ in D red to pᵢ by
completing the edge between x and pᵢ. Thin the sequence so that the
pᵢ and qᵢ form two monotone blue chains and the blue comparisons
between pᵢ and earlier qⱼ have a constant direction. For i < j, the
point pⱼ lies between pᵢ and pⱼ₊₁ in C. Since pⱼ is red to qⱼ and
pⱼ₊₁ is blue to qⱼ, convexity forces pᵢ red to qⱼ. All red entries
have the same sign by the triangle with x. This gives a half-graph
whose entire red region has x as a common page (`IntervalEdge.half`).

### Blue contacts and aligned half-graphs at a fixed root

[RootHalf.lean](RootHalf.lean) proves two consequences in the original
network. Fix a root x and a red sign d. Write P and Q for its neighbours
of signs d and 3 − d. Write < for a chosen blue direction.

* `catalogThreeContacts` works for either choice of <. At most three fixed
  points of Q suffice to provide a blue predecessor for every point in
  some final segment of P. In particular a single member of Q has blue
  contacts arbitrarily far out in P (`IntervalEdge.escapeTail`).
* `catalogGapOrAlignedHalf` gives a gap at x in one of the two orders or
  an infinite half-graph with rows pᵢ in P and columns qᵢ in Q. In this
  alternative both chains increase in the same blue direction, and there
  is a fixed t in P with pᵢ < t < qⱼ for every i,j. The label from pᵢ
  to qⱼ is d for i ≤ j and the chosen forward blue label for i > j.
  The direction and t can be fixed before prescribing any finite test E.
  All columns can be required extreme over E, meaning that every point
  of E is below or red to each column. The gap alternative here allows
  either sign. The earlier `catalogGapOrHalf` keeps the gap sign fixed.

For the first claim, take three points in the blue future of x forming a
directed red path of length two. For each of these points y, choose a
point a in Q with label d from y. If a sufficiently high p in P is red
to all three chosen points, it has label d to each. Thus p is blue to
each y and lies above all three. A blue midpoint p < w < x would then be
red to the entire path by the four-cycles y < p < w < x < y. This is
impossible in a red neighbourhood.

For the second claim, assume that both orders have convex blue contacts.
Each p in P is red to a tail of Q in some direction. By finite intersection
of blue contacts there is one direction for which such p can avoid red
contact with any prescribed finite subset of Q. Choose t with no red
tail in this direction by the first claim. After choosing a new row p
blue to the old columns, take a high column q red to p and blue to t.
The side constraints of [IntervalEdge.lean](IntervalEdge.lean) give
p < t < q and force all comparisons with the old rows and columns.

For any reverse midpoint qᵢ < wᵢ < pᵢ, the four-cycles force wᵢ red to
t, to every later row, and to every earlier column. For i > 0 this also
forces wᵢ blue to x. These conclusions hold for every choice of midpoints
(`AlignedHalf.crossings`, `AlignedHalf.midpoint`). They do not rule out
the half-graph or resolve representability.

### Reversing arrows at a root without gaps

[BoundaryTable.lean](BoundaryTable.lean) forces two half-graphs
and an entire red biclique together at any flat root x. Write < for a
chosen blue direction and → for a chosen red direction. There are chains
U,V,W with x → U and V → x, and x blue to W. The first two chains
decrease. For i < j the table is

| Pair | i to j | j to i | Diagonal |
| --- | --- | --- | --- |
| U,V | Uᵢ → Vⱼ | Vᵢ < Uⱼ | Uᵢ → Vᵢ |
| V,W | Vᵢ → Wⱼ | Vⱼ < Wᵢ | Vᵢ < Wᵢ |
| U,W | Wⱼ → Uᵢ | fixed red direction | Uᵢ → Wᵢ |

Thus the arrows on the biclique either record the order or reverse
only on the diagonal.

Split the outgoing order into its initial part A and final part B,
and the incoming order into C and D, with red edges only from A to D
or from B to C. Take a low a in A and a high z in D with a → z.
Any return z < w < a completes every tested edge from B to C, in
particular a fixed p → q. So w is blue to x.

Choose x → u → w → v → x. If u belongs to A and v to D, repeat the
return sufficiently far out to give a′ → v and u → z′. These edges
force a′ < w < z′, making w red to the new middle by the square rule.
This is impossible since both middles send arrows to p.

Thus, reversing both directions together if needed, we can always
arrange u in B. It misses q since both point to w, so u < p.
Every return sees **all** such u in red by a < u < p < z and
u blue to z. Take Uᵢ = u and Wᵢ = w, and choose Vᵢ in C sufficiently
low with Uᵢ → Vᵢ. Test each edge Uᵢ → Vᵢ on all later returns.
Then Vᵢ → Wⱼ → Uᵢ, forcing Uⱼ to miss Vᵢ and hence Uⱼ < Uᵢ.
The low choice of Vⱼ ensures Uᵢ → Vⱼ and Vⱼ < Wᵢ since Uᵢ → Wᵢ.
Thinning fixes the two remaining directions.

Every Uᵢ now witnesses a gap. For j > i the point Wⱼ violates
convexity at Uᵢ. Interleave V and W after any finite initial segment
of U. This gives a single half-graph with all those U points as
roots, and every column violates convexity at each root. If mixed
half-graphs are absent, both Vᵢ and Wⱼ lie strictly between Vⱼ and Wᵢ
and Vᵢ → Wⱼ ([BoundaryGap.lean](BoundaryGap.lean)).

### Extending a prescribed triangle at a root without gaps

[GapRoot.lean](GapRoot.lean) proves `catalogGapOrRectangle`. Fix any
cyclic red triangle x → p → y → x, in either red orientation. If x has
no gap in either order, there are two infinite chains starting at p
and y in the respective signed neighbourhoods of x. They run in
opposite blue directions. Every edge between the chains completes a
triangle with x, and **every finite subrectangle has infinitely many
simultaneous common pages blue to x**. In particular all three edges
of the original triangle have infinitely many pages
(`IntervalEdge.RootRectangle.pages`). Consequently if one edge has only
finitely many pages, all three vertices admit gaps.

Write C for the order of p and D for the order of y. Each member of D
is red to exactly one end of C. Existence follows from convexity and
uniqueness from `ray`. Both possibilities occur by `escapeTail`. The
same applies with C and D interchanged. On a red edge py, the two
ends differ by `across` (`otherEnd`). Thus the red edges fall into two
families. In one, y is red to an initial segment of C and p to a final
segment of D. The other has the opposite choices.

For the first family we can take a red pair arbitrarily low in C and
high in D, by going first along one red tail, then along the other.
Iterate starting at p,y. Since each red ray persists farther out,
all the cross edges are red (`expand`).

For any finite sample of edges of the first family, take a pair of
the other family with c in C high and q in D low over the sample.
Each tested endpoint t is blue to both c and q, by independence
within each order and `sameEnd` across them. Thus q < t < c. A return
c < w < q forces w red to every tested endpoint. Any one tested edge
makes w blue to x by the triangle rule. Taking c high over an
additional finite set forces w outside it. This proves `commonPages`
even when the tested edges do not form a rectangle.

For an aligned half-graph the fixed bound is a blue contact above
every first endpoint. Thus the diagonal edges all belong to the same
family. Taking the corresponding common pages shows that every finite
selection of rows and columns has infinitely many simultaneous red
neighbours blue to x (`AlignedHalf.commonPages`).

## Transitivity on directed red edges

Suppose label-preserving self-maps can move any directed red edge to
any other. One of the two red signs d must have independent blue
midpoints for every pair of that sign (`RedTransitive.direction`).
Indeed, if some x → y has a red edge between two points on paths
x < p < y, transport this configuration to any v → u. Every point w
on u < w < v is red to both transported endpoints by the blue square.
Hence all such w complete the same red edge and form an independent set.

Fix x. Take a limit of red neighbourhoods of arbitrarily high points h
with label d from x, as in `twoAbove`. This gives a block A. Any two
points above x outside A simultaneously lie below such an h, so they
belong to an independent set by the midpoint property. Two colours
on A and one elsewhere suffice. For the past, take arbitrarily low
points with label d *to* x (`ThinDirection.three`).

If the graph required six colours, `fourAtExtremes` would force four
colours above some point, a contradiction (`RedTransitive.five`).
Whether transitivity on pairs of each label is possible in the four-
or five-colour cases remains open.

## A shift graph on blue edges

The rows of a Ferrers relation are linearly ordered by inclusion.
For example, fix two vertex classes and include the pairs from the
first to the second that increase in a given linear order. This gives
a Ferrers relation. Allowing both comparisons or neither still gives
nested rows, up to the diagonal.

[Building.lean](Building.lean) shows that even a finite union of
Ferrers relations cannot agree with forward blue off the diagonal
(`noFerrersCover`). Fix a signed red neighbourhood and take all rows
from that neighbourhood. Build a blue chain xᵢ there. For i < j take
a marker wᵢⱼ with xᵢ → wᵢⱼ and xⱼ < wᵢⱼ. Each new row is chosen
high over all earlier rows and markers by `extreme`. Thus for k > j
the point xₖ differs from wᵢⱼ and cannot lie below it.
This is `catalogShiftArray`, which also allows the opposite blue sign.

Colour each pair i < j by a piece covering the edge from xⱼ to wᵢⱼ.
Ramsey's theorem gives i < j < k with the same colour on (i,j)
and (j,k). The two covered entries have neither cross entry forward
blue. Thus the two rows in that piece are incomparable. Equivalently
the shift graph on pairs of naturals maps homomorphically to the
graph of incompatible blue entries.

### Adding a freely varying partial order

[Generic.lean](Generic.lean) records three possible labels for a pair
with all other data fixed. The entries correspond to incomparability,
strict increase and strict decrease in an auxiliary partial order.
The hypotheses of `Poset.Generic` require legal triangles for all
compatible partial order positions, and the ability to change one pair's
position while retaining its profiles with a third point. A profile
may contain at most one blue direction.

Under these assumptions `Poset.Generic.constant` makes the three
entries identical. The key witness test starts with a profile that
changes from red to blue. Up to reversing signs and the partial order,
let the first two entries be 1 and 3. On a pair in the increasing
position demand a path of two red arrows. The two legs must themselves
be increasing, since otherwise the same red path could have a red chord
of sign 1. Testing triangles at the other positions forces each leg
to have profile (3,1,3) or (4,1,4). Demanding blue paths on the red
positions of those profiles, while retaining the third point, eliminates
the possible pairs of legs. Once changes between red and blue are
excluded, a cyclic completer forces the red sign to be constant as well.

Finally `Poset.catalogOrdered` applies the shift graph obstruction.
It excludes finite vertex classes with one comparison per class pair
having nested rows, even with the additional partial order satisfying
the stated hypotheses. The proof does not address dependent orders or
profiles permitting both blue directions.

## Rectangles or an induced matching

Call a set A **rich** if each finite subset has common red neighbours outside
every prescribed finite set. A **page** for a red edge is a common red
neighbour, equivalently a cyclic completer.

[Rectangles.lean](Rectangles.lean) proves `catalogRectangleOrMatching`.
Every saturated network on a nonempty base satisfies at least one of these
conditions.

* In `Nested`, a rich set A contains an infinite set T such that every finite
  selection from T has arbitrarily fresh common red neighbours **inside A**.
  By `nestedRectangles`, choose any finite number of vertices from T. There
  are infinitely many choices for the vertices of the second part, with all
  cross edges red. Any finite selection of those vertices together with the
  original selection has infinitely many common pages. Taking nonempty finite
  parts gives a cyclically oriented complete tripartite red graph. The second
  part can depend on the first, and the pages can depend on both.
* In `OrderedBooks`, the infinite matching can avoid any prescribed finite
  set. The only red edges on its endpoints are the matching edges themselves.
  Every finite selection has infinitely many common pages. Blue comparisons
  between different pairs are the same for every increasing pair of indices.
  By `orderShapes`, either the pairs follow each other in blue order, or
  all comparisons between a source and a target of different pairs have
  one fixed direction.

The proof thins a matching in A to make the matrix of four comparisons
constant. Any red entry then gives T on one side of the matching, with
all sufficiently late opposite endpoints providing the required neighbours.
If `Nested` fails, `finiteIntersection` also shows that every rich set meets
at least one class of any rich three-set cover in only finitely many points.

### Three infinite chains in the nested case

[Nesting.lean](Nesting.lean) characterizes nesting by three blue
chains x, y and z. For each ordered pair of chains (x,y), (x,z), (y,z),
the cross label is a fixed red sign whenever the first index is at most
the second. It has a second fixed label below that diagonal. Build
the chains by choosing a new inner point, a common neighbour in the
rich set, and a common page outside the previous choices. Apply Ramsey
to the nine comparisons between successive triples and stagger the
indices to include the diagonal.

If all three remaining labels are red, the chains form a cyclic complete
tripartite red graph. Each chain has a further chain of points that
distinguish two of its members by opposite red signs. Those points see
the other two original chains entirely in blue (`InfiniteTriangles.splitters`).

Otherwise two chains form a half-graph, with a red edge from the first
chain to the second exactly when the indices satisfy `i ≤ j`, ignoring
orientation. For each finite prefix of the diagonal edges, a tail of
the third chain provides common pages, or for each finite prefix of
the third chain, a tail of the diagonal edges shares all those pages.
For one blue direction the diagonal edges have pairwise disjoint sets
of midpoints (`HalfGraph.uniqueIndex`). Combined with the induced matching
in the absence of nesting, this gives `catalogNesting`.

### Simultaneous completion in the absence of half-graphs

[Splitters.lean](Splitters.lean) uses a frame whose lower class realizes
its limiting column. Use its blue direction in this argument. Repeatedly
choose x in L realizing the column on all earlier rows. Take a red
neighbour h in H and complete the row by `h < v < x`. The cut puts v in W.
Every later x is below the old h and red to the old v.

After Ramsey thinning, an asymmetric red versus blue comparison between
two sequences would give a half-graph. In its absence, x and h form an
induced matching, and v is red to all x at other indices. A blue comparison
between h and v at different indices would give a blue square with a blue
diagonal or violate the cut. Thus each v completes every matching edge
except its own. Keep even matching edges and odd completers to obtain
`catalogSimultaneousBooks`. The same proof with a prescribed first row
gives `Frame.pageTest`. For all sufficiently accurate realizations x,
every red edge from x to H has infinitely many completers in W.

[Uniform.lean](Uniform.lean) gives a further restriction when there is
no red half-graph. At every sufficiently accurate x in L there is a sign
a such that x has red neighbours in both L and H. Every such g in L and h
in H satisfies `L(g,x) = L(x,h) = a`. To prove this, take a return
`h < v < x` and demand a two-step red path of sign a from v to x.
Its middle point g cannot be in W, by the sign at v in the limiting
column. If g could lie in H for arbitrarily accurate x, we could extract
two induced matchings with the same lower endpoints and opposite red
signs. A blue square between the two matchings forces a red diagonal
incompatible with the signs on their common pages. Thus g lies in L.
The block property there gives the uniform sign (`Frame.uniformTest`).

[Contacts.lean](Contacts.lean) proves that, in the absence of a half-graph,
a finite list of realizations in L suffices to force all common red
neighbours into W. Otherwise alternate increasingly accurate realizations
with a new common neighbour outside W of all realizations so far. Each
later realization sees that neighbour in blue, giving a half-graph after
thinning. The argument works for any family of realizations containing
arbitrarily accurate ones. If there is also no staircase of opposite red
signs, the same reasoning with directed edges gives a sign independent
of the choice of sufficiently accurate realization (`Frame.fixedSign`).

Now take finitely many frames admitting arbitrarily accurate realizations
in a common rich set A. Their finite lists can be combined, giving
infinitely many points in the intersection of their walls red to any
finite sample of A. Use the sign of one such point in each limiting
column to divide the frames into two groups. By simultaneous choice
of extremes, the members of each group have infinitely many common lower
points and infinitely many common upper points (`Frame.twoGroups`).

### Intersections of several walls

[WallOverlap.lean](WallOverlap.lean) continues under the hypothesis that
there is no half-graph. Write `P.Often B` if the lower realizations of P
can be chosen in B on arbitrarily large tests. If P often occurs in the
wall of Q, then Q often occurs in the wall of P. Indeed, apply the finite
contact test for P with its realizations restricted to the wall of Q.
Any sufficiently accurate realization of Q is red to the selected points.

Among any three frames, two walls have infinite intersection
(`Frame.threeWalls`). Otherwise, in each frame its own realizations occur
in L and those of the other two must occur in H and W in some order.
Two frames occurring in the same class would have infinitely many
common wall points by richness. But reciprocal occurrence in W would
then pair up three frames, which is impossible.

Now assume there is also no nesting. For a nonempty finite family of
frames with the same orientation, pairwise infinite wall intersections
imply infinite intersections of all the walls and of all the lower
classes (`Frame.commonIntersections`). Indeed no frame can often occur
in another wall, by the finite overlap bound. Occurrence in H defines
a strict partial order on these frames by the blue cuts. At one end
is a frame whose lower class admits realizations of every frame.
At the other end is a frame with realizations in all the lower classes
at once. The first gives the common wall points by the contact tests.
The second gives the common lower points directly. Grouping frames by
where they occur in any fixed frame gives at most three groups with
both conclusions in each nonempty group (`Frame.threeGroups`).

[WallColour.lean](WallColour.lean) gives a common two-colouring for
both orientations. The vertices are frames with `LowContacts`, which
include all frames obtained from returns. Two are adjacent when their
walls meet only finitely. Under the same hypotheses of no half-graph
and no nesting, `Frame.wallBipartite` gives a proper colouring. Within
one orientation, infinite wall intersection is transitive. In a finite
family of one orientation with an adjacent pair, `Frame.lowCrossing`
gives a single red edge crossing between L and W in every frame of the
family. Both ends can be chosen arbitrarily low in that orientation.

### Earlier conditional arguments

The next two arguments are independent of the exclusion of all proper
three-colourings in `Four.lean`. Their lower bounds are subsumed by
`catalogFour`.

#### Three colours force nesting

[ColourRectangles.lean](ColourRectangles.lean) proves `Cut.nested`.
All three profile families allow the following choice over arbitrarily
large tests, after fixing the direction and colours. Take a low point
targeting i and another low point x of colour r targeting j, with i, j, r
distinct. The first gives a return whose high point and middle point both
have colour i. The second has a blue exit to that high point.

In the limiting column of the return middles, the forward blue class is
exactly colour i. The red class W contains infinitely many points of colour j.
Otherwise the other blue class would contain almost all of colour j. By
`finiteSide` it could then contain only finitely many points of colour r.
Deleting those two finite exceptions would make all three classes independent,
contradicting `frameObstruction`.

Each x belongs to W because of its blue exit into colour i. These x supply
arbitrarily fresh common red neighbours of any finite selection of the
colour-j points in W. This proves nesting inside W. If nesting fails,
`fourColours` uses ultrafilter compactness to obtain a finite obstruction
to three-colouring.

#### Reflections and abelian groups

[Symmetry.lean](Symmetry.lean) proves `noReflections`. Suppose that for
any two points there is an involution taking the first to the second,
reversing every arrow and permuting the classes of a proper three-colouring.
Fix a recurring pure extreme with target colour i. For each possible
colour of that extreme, choose a reflection taking a representative to
colour i. Enlarge the cut's test set by its three reflected images before
choosing the extreme. Its corresponding reflection is then a pure point
on the opposite side of the cut with colour i. The target forces a red
edge, but every red crossing has a mixed endpoint.

Now suppose translations on an abelian group preserve the labels.
Translating any red triangle by a red step changes the colour at each
vertex. This permutes the three colours cyclically. Thus the increment
modulo three is the same at the endpoints of every red edge, since each
edge belongs to a triangle. Any two points have a common red neighbour,
so the increment is constant everywhere. Every translation is a composite
of two such red steps. It follows that the maps `x ↦ s - x` preserve the
colour partition too, since a translation takes any pair to its reflected
pair in reverse order. This contradicts `noReflections`.

The argument below removes the three-colour hypothesis for abelian groups.

## Conjugation orbits in a group representation

Suppose all left and right translations preserve the labels. The
two signed red neighbourhoods of the identity are each linearly
ordered by blue. Conjugation preserves those orders. If an element g
moves a red element x by conjugation, the sequence of conjugates
of x by successive powers of g is strictly monotone and hence infinite.

Every group element is a product of two red elements, by applying
the witness table at the identity. If all red elements commuted with
each other, the group would be abelian, which the next section rules
out. Thus one can even take g red. In particular groups with finite
conjugacy classes cannot admit such a representation
([`BiInvariant.infiniteOrbit`](FCGroup.lean)).

There is a further restriction on **all** groups with both translation
actions preserving labels. Some finite sample cannot be covered by
any two blocks. Otherwise a limit of such covers over finite samples
would cover the base by two blocks. Being a block persists in the
limit because a violation is witnessed by just three points.

In the absence of a red half-graph, some extreme region is contained
in two blocks by [`Frame.twoBlocksAtEnd`](ExtremePalette.lean).
Hence even a map preserving just the forward red edges on that
finite sample cannot take it into that region. In a bi-invariant
representation, given finite samples F and E, choose t extreme over
all z⁻¹x with z in F and x in E. Left invariance makes every zt
extreme over E, and right invariance preserves all labels on F.
Thus a red half-graph is necessary
([`missingAtEnd` and `catalogBiInvariantHalf`](BlockTest.lean)).

## No abelian group representation

[Abelian.lean](Abelian.lean) proves `catalogNoAbelian`. For any abelian
group X and any saturated network on X, there are x, y, t with
`L(x+t,y+t) ≠ L(x,y)`. This rules out every colouring of differences on
such a group. It leaves open the case of arbitrary representations.

### Moving a finite sample

[Spread.lean](Spread.lean) first gives a result with no group hypothesis.
In a partition into blocks L, H, W with no blue edge from H to L, suppose
H contains a red edge. All points in L high over its endpoints must be
red to both. They complete the edge and so form an independent set. Thus
on the set of points high over these two endpoints, one colour suffices
for L and two each for H and W. If H is independent already, five colours
suffice everywhere. Hence in every model some red edge has a five-colourable
upper extreme set (`upperFive`). If every finite red graph in the model maps
into the upper extreme set of each red edge, `fiveOfSpread` gives a global
five-colouring.

Now suppose translations preserve labels. Any finite sample F can be moved
high over any finite test E. Choose the shift high over all differences
`e - f` for e in E and f in F. The same works for moving F low.

[Translation.lean](Translation.lean) chooses a partition for which these
moves can also preserve the three classes on F. Start with a partition
and choose a maximal family of forbidden finite colour patterns that can
be avoided simultaneously on every finite subfamily. Include all patterns
absent from the initial partition. An ultrafilter limit gives a colouring
avoiding the whole family. Every finite pattern in it recurs within a
fixed finite set of shifts from any position, since otherwise a limit
of translates would avoid one more pattern. Allowing for those finitely
many shifts in the high or low test gives `Repeats.extremeShift`.

If H contains an edge, moving any pair of L high over that edge shows L
is independent. Inversion reverses both labels and exchanges the sides,
so we can choose H independent in all cases.

### Why H must be a coset

[Wings.lean](Wings.lean) writes `Wing d` for the part of W missing red
sign d within W. An isolated point belongs to both parts. For l in L and
h in H there is a sign d with

    Wing d + (l - h) ⊆ H.

Indeed, translate l arbitrarily high while keeping it in L. Its label
at h has to be red. If it has sign d, the same shift of any tested
`x + (l - h)` with x in `Wing d` is a high neighbour of x of sign d.
By `Partition.control` it lies in H. Preserve its class when shifting.
Testing a proposed counterexample for each sign simultaneously gives
`moveHigh`. Dually `moveLow` sends one part into L by adding h − l.

Suppose the displayed inclusion holds and x in `Wing d` has a red
neighbour y in W. Replace h by `x + (l - h)`. The new sign must still
be d, since the opposite choice would put `h + (y - x)` in H, red to h.
Thus `h + (z - x)` belongs to H for every z in `Wing d` (`shiftWing`).

Take a nonzero shift t preserving membership in W for both ends of a
red edge there. Applying `shiftWing` at the appropriate endpoint gives
`H + t ⊆ H`. Take r red to 0 with `t < r`. Then `H + r ⊆ W` by independence
and the cut. In fact the translate lies in a single `Wing d`. To see
this, suppose it contains a source and a target of internal red edges
of W. At the preimage h of the source, apply `shiftWing` with the sign
given by `moveHigh`. If it acts on sources, move the source to a red
neighbour of the target. If it acts on targets, shift by the difference
between the target and a red neighbour of the source. Either way two
points of H are red to each other.

[Cosets.lean](Cosets.lean) proves closure of H under `x + (y - z)`.
If there are no isolated wall points and some high move acts on the
part containing H + r, apply `shiftWing` to pairs from that translate.
This gives closure with a fixed x, which implies closure for all x.
Otherwise a fixed wall point w satisfies `w + (l - h) ∈ H` for every l,h.
Use an isolated point if one exists, and otherwise any point in the part
used by every high move. Applying two such reflections shows that all
differences in L are periods of H. Fix l. If some low move acts on the
part containing H + r, L contains a translate of H. Otherwise all low
moves use the other part, so L contains a translate of H in this case
too. Thus all differences in H are periods.

### The last two configurations

[Residues.lean](Residues.lean) takes the quotient by the periods of H,
with H as residue 0. Red edges always change residue, so at least four
residues occur. Each part of W occupies a single residue. This follows
from `moveHigh` for any part it uses. If only one part is used, say with
residue a, then all of L has residue −a. If any low move uses this same
part then `a + a = -a`. The three residues 0, a, −a form a subgroup. A
red edge of displacement −a exists by moving an L point high over an H
point while preserving both classes. Translate this edge outside the
subgroup. Both ends now lie in the other part of W, contradicting its
independence. Thus a low move puts the other part in a single residue too.

[Cyclic.lean](Cyclic.lean) shows that for wall residues a,b the only
possibilities are 0, a, b, −a, −b. The negative residues come from
`moveHigh`. After exchanging a and b if needed, `b = a + a` and −a is
distinct from a and b. Write d for the missing sign at a. A step of
residue a cannot have label d, by translating it from the first wall
part to the second. A step of residue −a cannot be forward blue, by
translating it from H into L.

* If −b = b, pair the colours 0 with a and b with −a. In each pair
  the forward difference is a, so both pairs lack red sign d. This
  contradicts `noPairing`.
* Otherwise `b + b = -a` and residue −b also excludes forward blue.
  Take distinct x,y in H. Choose p,z with a path of two d steps
  from p through x to z and a forward blue path from p through y to z.
  Each of the two red steps has the same residue as its corresponding
  blue step. Only b permits both labels. Thus the total residue is
  −a, excluding forward blue and the reverse of d. The red path excludes
  d and the blue path excludes backward blue. This exhausts the labels.

## Triangles with a unique completion on some edge

[Private.lean](Private.lean) calls an edge of a red triangle **private** when
the third vertex is its only page. The hypothesis `PrivateTriangles` says
that every red triangle has at least one private edge. We now exclude
this case. The following conditional results motivated the proof.

* Every rich set induces a star forest. If both endpoints of an internal
  red edge had other neighbours there, a common page of these four vertices
  would give a triangle with alternatives on all three edges.
* In a cover by three rich sets, at most one pair of classes can overlap in
  two or more points. More generally, `smallIntersection` shows that any
  rich set meets at least one class in at most one point. Otherwise choose
  two points of the intersection with each class. Their common neighbours
  have at most three possible locations, since two points in a star forest
  have at most one common neighbour in that forest.
* `privateTest` transfers both restrictions to an arbitrary finite sample.
  One can enlarge the sample so that any three fresh points whose red
  neighbourhoods cover the enlargement meet the restrictions on the
  original sample.
* `catalogPrivateGrid` gives an infinite induced matching outside any
  prescribed finite set. One side of the matching is fixed in advance.
  For any finite selection there are infinitely many common pages z such
  that every red edge from z to a selected endpoint on that side has
  the corresponding opposite endpoint as its **only** page.

[Multiplicity.lean](Multiplicity.lean) strengthens the return restrictions.
By `multipleContacts`, if an old point x meets the middle and one extreme
in red, both edges have arbitrarily many common neighbours on sufficiently
large tests. This follows by applying `Partition.escape` in a limiting
column. The bound is specified before choosing the enlargement.

For a wall that is a star forest, `Partition.fullSide` shows that one
fixed blue side receives both red signs from every wall point. If x
lacked one sign into L and y lacked one into H, each would have infinite
degree in W. The block conditions and `Partition.noWall` exclude x = y.
The two centres must be blue to each other, and a witness of the two
missing signs would be a shared leaf in W.

Under `PrivateTriangles`, this yields `privateSeparation`. In every return
on an enlarged test, one extreme has no old red contact in common with
the middle. In fact at most one pair among the three roles can have
any old red contact in common (`privatePattern`). For one of the extremes,
its red contacts on the old sample are exactly the blue side of the
middle corresponding to that extreme (`privateExactSide`).

In this branch, `privateFrameGrid` in [Rectangles.lean](Rectangles.lean)
fixes both classes of the grid for **each** limiting frame. The pair of
classes for the matching and its common pages can be chosen from (W,L),
(L,H) and (L,W), with the same choice for every finite exclusion. A star
forest has at most one common neighbour per pair, so `twoSideObstruction`
rules out H as the only class with an infinite matching. If W supplies
the matching, L supplies the pages by realization of the column. For an
L matching, richness gives a class of common pages and the absence of
nesting excludes L itself.

### Opposite stars at a shared point

[LowAnchor.lean](LowAnchor.lean) and [Opposite.lean](Opposite.lean)
prove `Frame.oppositeFans` under `PrivateTriangles`. Every limiting wall
shares a point with a second limiting wall. That point has infinitely
many red neighbours exclusive to the first wall and infinitely many
of the opposite sign exclusive to the second. The two walls together
receive infinitely many contacts of both signs from every point.

Suppose no such partner exists. The wall must then be disjoint from
every wall whose lower side meets the old lower side finitely, by
`wallUnion` and `oppositeStars`. The same holds for the upper sides.
The proof of sparse transitivity now works for any blue path of length
two in W with red endpoints. Indeed one endpoint must be a leaf, and
one can reverse blue to place that leaf last. Disjointness keeps the
other two vertices off the new wall.

Orient blue so all wall points see both red signs in L. Choose two
centres of infinite degree and name them q and p so that `q < p`.
Choose a leaf y of p and seek low points l in L preceding y. Take
low neighbours of p with the sign of y. They precede y, and a contact
of the same sign in L excludes H. If they are forced into W, they are
leaves. Take h high in H with the sign of p at l and complete a return.
The new upper side meets H finitely, so the new wall misses W. Since
p is blue to h and q is blue to l, the cut puts p below and q above,
contradicting `q < p`. This gives `Frame.lowAnchor`.

But the construction in `Frame.centreAbove` only used the old edge
to get low points in L below a sparse y. Given those points directly,
`Frame.wallPath` forces a blue path in W through y with red endpoints.
This contradicts transitivity and proves the partner exists.

### Excluding the private-edge hypothesis

[ExtremeLeaves.lean](ExtremeLeaves.lean) and [Universal.lean](Universal.lean)
prove a stronger result, `Frame.notSparse`. In every limiting frame at
least one of the following holds.

1. One of L and H admits nesting.
2. Two distinct wall points have infinitely many common neighbours in W.
3. A red edge in W joins two points of infinite degree in W.

Suppose all three fail. Call an infinite-degree point of W a centre.
Call it high if it has wall neighbours arbitrarily high over finite
tests, and low dually. Every wall neighbour of a centre is sparse.

A high centre p has no sparse blue successor q in W. Choose a high
neighbour h of p in W avoiding the finitely many wall neighbours of q.
Take l low in L with the same sign at h as p, and complete the return
`h < w < l`. In the limiting frame Q, the two lower classes meet
finitely. Thus q cannot be in the new wall. Neither can p, since
`roleContacts` would put a neighbour of p of the same sign as h in
the new wall, contrary to the opposite signs at shared points.
Now p is blue to l and q is blue to h. This puts p above the new cut
and q below, contradicting `p < q`.

There is at most one high centre. Otherwise take a high neighbour of
one avoiding the finite set of common neighbours. It must be a sparse
successor of the other. Dually there is at most one low centre. Nor
can a centre be both high and low, since another centre exists and
has a sparse neighbour blue to the first.

For every sign occurring at p inside W, we need arbitrarily high
neighbours of that sign in H or W. If this fails, a final segment of
the signed neighbourhood lies in L. Every point on the segment is red
to all of H. Indeed a blue edge to H would lead to a later neighbour
of that sign outside L. Take `v < u` on the segment and choose z above
v with the sign missing at u in L. Since v is red to all of H, z lies
in W. The sign of u at z cannot occur into H. By escape, it occurs
infinitely often in W.

Take a sparse neighbour of z in W and use it to find a point h in H
above z and high over the finite set of common wall neighbours of p
and z. Take y above h with the sign of v at p. The cut excludes L
and adjacency to v excludes H. Thus y lies in W and must precede v,
since the final segment lies in L. Now `y < v < z < h < y` forces yz
red. This contradicts the choice of h. Reversing blue supplies the
corresponding low neighbours.

On a wall path `w < y < z` with wz red and y and z sparse, separation
at z puts w in the new wall. The opposite signs at w force sufficiently
low neighbours of w of the sign of z into the new lower class. Since
it meets L finitely, the low neighbours just obtained in L or W must
eventually lie in W. Thus w is a low centre. The dual applies to z
when w and y are sparse.

Choose a centre p that is not low, and a wall neighbour y. The low
neighbours at p of the sign of y give arbitrarily low points of L
below y. Use `Frame.wallPath` to get `w < y < z` with wz red, avoiding
the possible low centre at w. Then w is sparse and z is a high centre
different from p. Repeating with z gives a second high centre, a
contradiction.

The proof also gives partial information if the second case is allowed.
Assume no class admits nesting and only finitely many red edges join
centres. There are only finitely many high centres (`Frame.highFinite`).
A high neighbour of one can be taken outside the endpoints of those
finitely many edges. It is sparse and must be red to every other high
centre in the finite test. Infinitely many high centres would therefore give
nesting in W. The dual holds for low centres. If both signs occurring
inside W are available on the respective sides as above, the argument
with paths shows that every centre is both high and low. Consequently
there are finitely many centres and each sees every sparse wall point
in red (`Frame.completeWall`). A single finite test then excludes all
blue edges from sufficiently low points of L to sparse wall points
(`Frame.noSparseExits`).

### A fixed edge with many alternatives

[Alternatives.lean](Alternatives.lean) uses the three cases above. In
the first case, any two distinct points in the inner set have infinitely
many common neighbours in the outer set. Thus in some rich set A we
have either two points x and v with infinitely many common neighbours
or adjacent centres x and y. In the first case choose y among the common
neighbours. In the second take a neighbour v of y other than x.
In both cases x has infinitely many neighbours in A.

Fix any n of those neighbours distinct from y. Richness gives infinitely
many z red to all of them and to x, y and v. Each such z completes xy,
all n neighbours complete xz and v completes yz. This proves
`catalogAbundant`. For n positive the resulting triangles all have
alternatives on every edge. The statement `catalogAlternatives` gives
the first alternative of `catalogPrivateGrid` directly.

[AlternativeTest.lean](AlternativeTest.lean) transfers this to a single
finite test for each m and n. In every return over that test one of the
three vertices completes either two n-edge stars joined at their centres
by a red edge, or all the edges of a red complete bipartite graph with
parts of size two and n. The test contains the entire diagram and m
additional common completers. There are infinitely many such completers
in the base. In the absence of nesting the middle point of the return
must work. The proof of `alternativeTest` obtains the test by compactness
and gives no numerical bound on its size.

## Arbitrarily many alternatives on all three edges

### Finding infinitely many centres

Call a point of L universal if it sees every point of H in red.
[FarWall.lean](FarWall.lean) shows that one universal point u forces
infinitely many centres in W. The sign missing at u in L occurs infinitely
often in W by escape. Each resulting z misses the sign of u into H, so
that sign occurs infinitely often in W at z as well.

Assume there is no nesting. If W has only finitely many centres, neither
failure of availability is possible. Each such failure would give a
universal point, possibly after reversing blue. Apply `Frame.completeWall`.
Take a centre p red to all but finitely many points of W, and a second
wall V whose union with W receives infinitely many contacts of each
sign from every point. If x is red to p, then the neighbours of x
of the same sign as p are blue to p, apart from p itself. Infinitely
many must therefore belong to V. In particular, take the infinitely
many x in V with the sign missing at p in W. All are centres in V.
This gives `Frame.otherCentres`. In the nested case the inner set
already consists of centres of the outer rich set.

### Edges between centres

[UniversalPair.lean](UniversalPair.lean) proves `linkedOrNested`.
Without nesting, some rich set contains infinitely many centres that
are each adjacent to another centre. Start with a wall W containing
infinitely many centres. Suppose only finitely many occur on edges
joining centres. At least one availability condition must then fail,
since otherwise `Frame.completeWall` makes the set of centres finite.

Reverse blue if necessary. A final segment of a signed neighbourhood
of p consists of universal points. Fix u in this segment. For each
later v, choose z above v with the sign missing from u into L. These z
are wall points red to u. There are infinitely many, since v can be
taken high over any finite set of proposed z.

Take h high in H. Choose y above h with the sign of u at p. As in
the earlier blue square argument, y lies in W below every v on the
segment. Each tested z is red to h or satisfies `z < h < y < v < z`
and is therefore red to y. Take a limit of the red neighbourhoods of h
to get a rich set A containing all universal points. Only finitely many
z can be outside A. Otherwise the corresponding y would supply common
neighbours in W for finite samples of an infinite subset of W, giving
nesting (`Frame.upperCover`).

By [UniversalDegree.lean](UniversalDegree.lean), each such z without
arbitrarily high wall neighbours has infinitely many universal neighbours.
Indeed its sign towards u misses H, so a final segment of that signed
neighbourhood must lie in L and must be universal. There are only
finitely many high centres. Thus u is a centre of A adjacent to
infinitely many other centres of A.

### Simultaneous alternatives

[AllEdges.lean](AllEdges.lean) uses adjacent centres x and y in A.
Choose n more neighbours of each inside A. Infinitely many z see
all the chosen points and both centres in red. This fixes xy before
choosing n. With nesting, choose x and n other points in the inner
set. They have infinitely many common neighbours in the outer set.
Choose y and n other points among these. This time y may depend on n.
Both constructions yield `catalogUnboundedMinimum`.

[Joint.lean](Joint.lean) gathers these finite choices for several x at
once. Their union is still a finite subset of a single rich set. This
is why the same infinite family of z works for the entire selection.

[Simultaneous.lean](Simultaneous.lean) upgrades the conclusion when
there is no red half-graph. Given finitely many infinite subsets of a
rich set, repeatedly choose one fresh member of each and a fresh common
neighbour of all earlier choices. Thin the rows so that all labels
between distinct rows are constant for each ordered pair of positions.
If a common neighbour saw later selections in blue, two positions
would form a half-graph. Hence earlier neighbours also see later
selections in red. Keep the selections at even indices and the common
neighbours at odd indices. The same reasoning inside the outer set of a
nested pair gives infinitely many adjacent centres there. Applying the
construction to the neighbours of both ends of finitely many edges
gives `catalogInfiniteAlternatives`.

### Local half-graphs and complete tripartite graphs

[Tripartite.lean](Tripartite.lean) studies a fixed finite set I in a rich
set A. Suppose infinitely many points of A are red to every point of I.
Write T for these points. For each finite subset J of T there are
infinitely many points red to all of I and J, by richness. This is
`Layers`. With nonempty I and J the three parts have all cross edges red.
Their directions are forced by cyclicity. All sizes of J are possible,
but the third part may depend on J.

If two infinite parts can be fixed at once, we have `Tripartite`.
Otherwise `halfOfMissingPart` gives the following stronger obstruction.
Choose any finite sample F of A. There is a half-graph with chains x
and y such that

* each xᵢ lies in T,
* each yⱼ is red to every point of I and F,
* xᵢ and yⱼ are red to each other exactly when i ≤ j.

The choice of F precedes the choice of the two chains. To see why this
works, require the pages in the simultaneous selection proof to see F
and I in red. If the reverse comparisons are red after thinning, we
obtain the two infinite parts. Otherwise the same array gives the
required half-graph. In particular every point of I is a common red
neighbour of both chains. Taking singleton sets I at the infinitely many
centres given by `manyCentres` proves `catalogRootDiagrams`.

These diagrams also arise from intersections. Given any cover by three
rich sets and another rich set D, one covering class A supplies common
red neighbours of arbitrary finite samples of D. Thus every finite
I in the intersection of A and D has `Layers`. Applying this argument
to each of the three covering sets shows that at least two of their
three pairwise intersections have this property (`extendsTwo`).
By `layerTest`, any finite sample can be enlarged so that every triple
of fresh points whose red neighbourhoods cover the enlargement obeys
this conclusion on the original sample. The proof gives no size bound.

### When infinite simultaneous alternatives fail

Call the half-graph condition above for I = {p} persistence at p in A.
If it fails, one finite sample excludes every such half-graph for that
root. Given a finite family of edges between centres in A, combine
these samples for their endpoints. The simultaneous selection argument
then works at all endpoints at once. In particular if there are
infinitely many linked centres and no persistent half-graph,
`alternativesOfLinked` gives infinite simultaneous alternatives.

It remains to examine nesting. In the three chains x, y and z supplied
by `nestedTables`, each earlier chain sees the same or later indices
of each subsequent chain in red. The union of x and y is rich, with
arbitrarily late z supplying the pages. If y and z form a half-graph,
take the anchor x₀. Passing to a common tail of y and z lets z see any
finite sample of the union of x and y. This gives persistence.

Otherwise y and z are completely red to each other. Now the union of
x and z is rich too, using y as pages. If x is completely red to either
other chain, their union gives infinitely many linked centres. The
remaining case gives `DoubleHalf`. Both x,y and x,z are half-graphs
with the same indexing. For any finite selection from x, take tails of
y and z starting at or beyond the largest selected index. This gives
two infinite parts simultaneously (`DoubleHalf.parts`), while the
starting indices may depend on the selection.

## A fixed pair with two infinite parts

[ThinHalf.lean](ThinHalf.lean) proves `catalogPairParts`. If there is no
red half-graph, two **distinct** points have an infinite complete red
bipartite graph in their common red neighbourhood. Previously the
selection argument at a single root allowed different infinite parts
for different roots. The new argument makes both parts work for the
same two roots. Every red triangle is cyclic, so the direction of a
single edge between the infinite parts determines all cross directions.
The roots cannot be red to one another since they send the same arrow
to a common point. Taking a blue chain in each infinite part gives
`catalogPairChains`.

Call a rich set thin if each distinct pair in it has only finitely many
common red neighbours in the set. If some rich set fails this condition,
`layers_iff` gives `Layers` for a pair. In the absence of a half-graph,
`Layers.simultaneous` then gives the two fixed infinite parts. Thus the
central step is `ThinRich.half`, which forces a half-graph when **all**
rich sets are thin. In particular, if B admits fresh common contacts
in a thin set A on every finite test, then A and B have at most one
point in common (`ThinPairs.oneMeet`).

### Extreme neighbours inside the wall

Here L and H refer to the forward blue direction, irrespective of which
side realizes the frame. A point is high over a test if every tested
point is below it or red to it. Low is the reverse condition. An
internal sign at a point of W is a red direction realized from that
point to another member of W.

First show that each internal sign can be realized arbitrarily high
in H or W. Otherwise the sign has a final segment in L red to every
point of H. [UniversalThin.lean](UniversalThin.lean) constructs a second
frame Q from this segment. Two points of the segment can be distinguished
by opposite red signs from a point of H. This point has no red neighbour
in H. Using it to constrain the returns yields infinitely many shared
wall points, with almost all of Q's lower side in the old wall and
almost all of Q's upper side in the old lower side.

[Crossing.lean](Crossing.lean) rules out these two almost inclusions
whenever the walls meet infinitely. Write P for the old frame. The two
lower sides meet only finitely, so each shared wall point has opposite
internal signs in the two walls. Choose shared points x and y with the
same internal sign in P and identical labels to every exception in
Q.L outside P.W. They cannot be red to each other. Use the witness
rule for a red path x,t,y with both steps of that sign. Then t is
outside both walls. It cannot be an exception because x and y see it
with opposite signs. Thus t lies in Q.H.

Take b high in P.H with the same sign at y as t, testing t and every
exception in Q.H outside P.L. This gives t < b. Obtain c above b with
the same sign at x as t. The sign excludes Q.W, the cut excludes P.L,
and the high test excludes the exceptions in Q.H. Thus c lies in Q.L.
Since t and c have the same sign at x, they cannot be red to each
other. Now t < b < c forces t < c, violating the cut of Q. This proves
high availability. Reversing blue proves low availability.

[ThinCuts.lean](ThinCuts.lean) upgrades low availability to a fixed
wall point with arbitrarily low red neighbours **in the wall**. If none
exists, a blue path x < y < z in the wall cannot have red endpoints
(`lowOfShortcut`). Thus blue is transitive there. Two distinct low
contacts in L at a wall vertex give a finite test controlling its
comparisons with wall points below a sufficiently low l in L
(`earlyBound`). These facts allow returns with l and w in L and h in W.
In the new frame almost all of L is on the upper side. Both ends of a
fixed red wall edge must also be there, although thinness allows only
one. Reversing blue again gives the high version.

### Three frames force a half-graph

[WallExtremes.lean](WallExtremes.lean) now constructs Q with all but at
most two points of P.W in Q.L. Choose the high point h on P.W, then
use its missing wall sign for the low point in P.L. Thinness bounds
P.W intersected with Q.H by one point. Two shared wall points would
force sufficiently accurate middle points into P.L, bounding the
intersection of P.L and Q.W by one point. But even a single shared
wall point forces this last intersection to be infinite by low
availability and the opposite internal signs. Thus P.W and Q.W share
at most one point too.

Suppose there is no half-graph. The new Q must realize its column from
the forward lower side. Otherwise `excludeHighTest` would forbid the
arbitrarily high points of P.W in Q.L. Starting with such a forward
frame P, repeat the construction for Q and also reverse blue to obtain
S with almost all of P.W in S.H and only finitely many shared wall
points with P.

* Q.H and S.H meet in at most one point. Indeed an arbitrarily high
  point of P.W lies in Q.L and S.H and must be red to any finite test
  from Q.H by the cut. Apply thinness in S.H.
* Q realizes its column arbitrarily accurately in P.W by
  `finiteWallIff`, hence also in S.H. The finite contact test for Q
  makes common red neighbours of a fixed finite sample from S.H lie
  in Q.W. By richness of S.H and thinness of Q.W, the intersection
  of S.H and Q.W has at most one point.
* By `threeWalls`, Q.W and S.W meet infinitely. Even one shared point
  forces infinitely many points of Q.W in S.H by `sharedForcesHigh`,
  since the upper sides meet only finitely. This contradicts the
  preceding bound.

### How returns meet several walls

Assume there is no red half-graph. Given any finite family of frames
in either orientation, [CrossFrames.lean](CrossFrames.lean) gives one
finite test such that **every return meets each wall in exactly one
or two points** (`crossingFamily`).

The key is `finiteCommonList`. Fix any rich set A and any n. There is
a finite list from which we can choose a common red neighbour of any
n points in A. Otherwise choose successive n-tuples defeating all
earlier candidates. After each tuple choose a new candidate red to
all earlier tuples. Thin the rows to fix the labels between rows.
Some coordinate then sees later candidates in red and earlier ones
in blue, giving a half-graph.

For n equal to three, enlarge the list by `roleContacts`. No point of
the list can see all three points of a return in red. Two signs would
coincide, and the contact test would force a red edge inside a signed
neighbourhood. Thus no return over the enlarged test lies entirely
in A. Apply this to the wall and to the lower class of each frame.
In the frame's orientation, a sufficiently low point lies outside
the upper class by `excludeHighTest`. If the return missed the wall,
the cut would put the entire return in the lower class.

### Comparing different returns

Still assuming there is no red half-graph, take any supply of returns
over arbitrary finite tests. [CrossingLimits.lean](CrossingLimits.lean)
extracts infinitely many rows of low, high and middle points, with each
column a blue chain. Across distinct rows **exactly two of the three
pairs of columns are red**. The other pair is blue. The choice of pairs
is fixed over all rows (`returnPatterns`).

Allow each new row to test the earlier ones, then thin to fix all
labels between rows. The absence of a half-graph makes the red pairs
independent of the order of the rows. Each earlier middle sees some
later extreme in red by the return test. If the low and high columns
are blue across rows, then each low precedes all other highs. Blue
comparisons between the middle and either extreme across rows would
order two middle points in both directions.

To exclude three red pairs, write the rows as lᵢ,hᵢ,wᵢ. Orient arrows
so that l₂ → h₀. Cyclicity on triangles with three distinct indices
and the fixed labels give

    l₁ → h₀ → w₁     h₁ → w₀ → l₁.

Before choosing row 1, include witnesses for both red directions on
the blue pair h₀ < w₀. The witness h₀ → z → w₀ cannot see w₁ or h₁
in red by the equal signs. A red edge to l₁ would have incompatible
orientations from the two red triangles. This misses all three points
of row 1, which is impossible (`excludeCycleTest`).

If each new middle must realize a fixed frame on the test, both
extremes belong to its wall in the induced matching case. In the
complete red bipartite case exactly one column of extremes belongs
to the wall (`Frame.extremePattern`).

## A colour bound at one end or a half-graph

[ExtremePalette.lean](ExtremePalette.lean) proves `fourAtSomeEnd`.
If there is no red half-graph, four colours suffice on some upper
or lower extreme region. More precisely, in the orientation of any
frame P, the lower block and the wall cover some lower extreme region
(`Frame.twoBlocksAtEnd`).

Suppose instead every lower extreme region needs at least five colours.
The lower class and the wall together use only four, so the upper class
contains arbitrarily low points. Alternate choices of a lower realization
x and a low upper point y, testing all earlier choices and a prescribed
finite set E. Each new x precedes every earlier y by realization.
Each new y is red to all earlier x by the cut. Thinning gives an
increasing chain of realizations and a decreasing chain of upper points
forming a half-graph. Each realization agrees with the column on E, and
every upper point sees all tested lower points in red.

If both directions always need at least five colours, the descending
chain has arbitrarily high common red neighbours in the lower class
(`Frame.extremeBiclique`). Indeed, include the test of `extremeOrder`
in E. Every sufficiently high lower point is red to every member of
the chain by the cut, and such points exist by the other colour bound.

## Nesting is forced

[ForcedNesting.lean](ForcedNesting.lean) rules out the branch with no
nesting. The argument works with half-graphs present. The earlier
conditional arguments about thin sets and finite wall intersections
provide tools for this proof.

Recall that A is rich if any finite subset of A has a common red
neighbour outside any prescribed finite set. Nesting asks for a rich
set A and an infinite subset T of A such that the common neighbours
for finite samples of T can always be chosen **inside A**. In particular
`nestedRectangles` now applies unconditionally. Choose any finite set
of points from T. There are infinitely many common red neighbours in A.
Choose any finite subset of those neighbours. The two selections together
still have infinitely many common red neighbours. This yields complete
red tripartite graphs with any two finite part sizes and an infinite
third part in the original network.

### Why the walls have extreme points

Suppose nesting fails. The principle used repeatedly is `overlap`.
If all finite samples of D admit arbitrarily fresh common red neighbours
in a rich set A, then D and A meet only finitely. Otherwise their
intersection gives the inner set for nesting.

[NoTail.lean](NoTail.lean) removes the thinness assumption in the proof
of high and low availability. At the step involving a universal tail,
consider all wall points z above some member of the tail and having
the specified sign at a fixed earlier member u. There are infinitely
many such z. If arbitrarily high points in H with that sign at u were
available, they would be above any finite selection of z. A further
wall point above the high point and below the tail must be red to every
selected z by the blue square. This would give nesting in the wall.
The resulting bound permits the same construction of two incompatible
cuts as in `finiteOfCrossing`.

[NoNestLeaves.lean](NoNestLeaves.lean) makes a similar change in the
proof of extreme neighbours inside a wall. For example, in
`protectLower`, use the infinite set of low contacts of the given
sign below a fixed bound. Failure of protection forces each finite
selection of these contacts to have a fresh common red neighbour in
the lower class. Again this would give nesting. The remaining counting
arguments use finiteness of intersections in place of the earlier
bounds of one point.

Consequently **every** wall has arbitrarily low and arbitrarily high
points. Each wall P.W lies almost entirely in the lower class of
some Q and almost entirely in the upper class of some S. As before,
the sides here use the forward blue direction. Write A ⊆* B when the
exception set A ∖ B is finite.

### Ordering the other two walls

[WallSides.lean](WallSides.lean) starts with a P whose wall has
infinitely many points of infinite internal red degree. If necessary
use `Frame.otherCentres` to obtain it. Take Q and S as above, so that

    P.W ⊆* Q.L      P.W ⊆* S.H

First, Q.W is almost contained in a single side of P. Indeed, it
meets P.W finitely. After deleting finitely many points of Q.W, its
finite samples have arbitrarily fresh common red neighbours in Q.H
by `wallSupplyHigh`. These neighbours can avoid P.W, which meets Q.H
finitely. They can therefore always be chosen in P.L, or always in
P.H, by combining two finite tests if both choices failed. Whichever
side supplies the neighbours meets Q.W finitely by `overlap`. This
leaves the opposite side. The same argument applies to S.W.

To determine the sides, choose distinct points x and y in P.W, Q.L
and S.H with a common missing sign d into Q.L and S.H. Require x and
y to agree in their labels to every point of a fixed finite exception
set. This is possible because infinitely many centres have a neighbour
in the same intersection. Its sign fixes the missing sign in both
blocks, and there are only finitely many label patterns on the exceptions.

Choose u and v of sign d at x with u < y < v. The sign and the cuts
place u in Q.W and v in S.W. Both avoid the exceptions. Their common
sign forces u < v. Thus Q.W cannot be on the upper side of P with S.W
on the lower side.

Neither can the two walls lie almost entirely inside a single block B.
Choose u as above and use `outsideBlock` to get t outside B, red to u
and of sign d at y. Its label at x differs from d, so t avoids the
exceptions. Hence it lies in Q.H and S.L. The cuts make t red to
every point of Q.L intersected with S.H. In particular t sees both x
and its internal neighbour there in red. Cyclicity forces the label
from x to t to be d, a contradiction. This proves `orderedWalls`,

    Q.W ⊆* P.L      S.W ⊆* P.H

### The two red directions above a universal tail

This conditional argument is superseded by the exclusion below.

[TailClasses.lean](TailClasses.lean) treats failure of
`HighAvailable` without any restriction on nesting or half-graphs.
By `Frame.tailOfFailure`, some final segment U of a signed neighbourhood
of a wall point p lies in L and sees all of H in red. Write d for
the sign from p to U. Suppose v < x and the edge from u to x is red,
where u and v both belong to U. Then `Frame.Tail.split` determines
the position of x exactly. It is in L if the sign from u to x is d,
and in the wall if the sign from x to u is d. Each family is
independent and infinite even with u fixed.

The lower family B and the tail U give two simultaneous infinite red
bicliques (`Frame.Tail.twoBicliques`). Take H′ in H receiving sign d
from all of U. Every x in B is below every h in H′ by the cut and
the shared red sign at some u. Infinitely many wall points y of
sign d at p lie above some h in H′ and below all of U. For each x
in B choose v in U with v < x. The blue square x < h < y < v < x
forces x and y to be red to one another. Thus all four independent
sets can be fixed simultaneously.

Every point above a member of U is below a later member by
`Frame.Tail.later`. Indeed, given v < x with v in U, take w above x
of sign d at p. Since v and w share a signed neighbourhood, v < w.
Consequently every signed neighbourhood, even at a point outside U,
meets blue intervals arbitrarily late along U (`Frame.Tail.between`).
Fixing u in U, `Frame.Tail.interleave` gives w < x < z < y < s
with w, z and s in U beyond any prescribed member, x in L and y in the
wall, and sign d on both edges from u to x and from y to u.

### Exclusion of universal tails

[NoUniversalTail.lean](NoUniversalTail.lean) rules out the universal
tails of [TailClasses.lean](TailClasses.lean). Call a point of L
**universal** if it sees every point of H in red. By
`Frame.universalUnique`, two universal points u and v cannot both
miss the same red direction d into L. Write arrows for d. Choose
u → x with v < x. Then x belongs to the wall. In a red path
v → q → x the point q cannot be in L by the missing direction.
It cannot be in H since q and u both send an arrow to x. If q
belongs to the wall, `Frame.universalSign` at q forces the signs
from q to v and to x to coincide. Thus there are at most two
universal points, ruling out an entire final segment. This proves
`Frame.highAvailable` and `Frame.lowAvailable` without any restriction
on nesting, half-graphs or the wall.

[UniversalIsolation.lean](UniversalIsolation.lean) improves the bound
to **at most one universal point**. By `Frame.universalIsolated`,
a universal point u has no red neighbour in L. Otherwise write
u → x for such an edge and take q → u with q < x. The point q
lies in the wall, where its red contacts all have the sign from q
to u. A red path x → z → q forces z into H. The two paths
u → x → z and z → q → u then require opposite directions for
the red edge between u and z. Since u misses both directions in L,
uniqueness follows. Its red neighbours in the wall form an independent
set and each has arbitrarily high red neighbours in the wall.

[Available.lean](Available.lean) reaches **every signed neighbourhood
of every point**, including centres outside the wall. Within each
neighbourhood we can go arbitrarily high outside L and arbitrarily low
outside H (`Frame.highOutside`, `Frame.lowOutside`). For the first claim,
take a sufficiently late member a that is not universal. If a lies
in L there is some h in H above a. A member of the neighbourhood
above h is then above a and outside L. Reversing blue gives the
second claim. If u is universal, both signed neighbourhoods of u
have arbitrarily low members in the wall. At every red neighbour p
of u the sign from p to u has arbitrarily high realizations in the
wall above u.

[UniversalOrder.lean](UniversalOrder.lean) moves a universal point u
into the wall of a second frame Q. Write I for the independent set of
its old wall neighbours. Choose a high wall point w above u and above
the last tested member of I. To ensure the latter comparison, take w
red to a wall neighbour of u of the opposite sign. Choose a low point l
with the sign missing at w in the wall. Then l belongs to L and lies
below u by isolation. Take w < k < l. The square l < u < w < k < l
forces k red to u, so k lies in I by isolation and the cut. Every
tested member of I lies below k and must therefore be red to l by
lowness. The returns with middle point k give Q. Its wall contains u,
its lower class contains I, and every finite test of its column can
be realized in I. The intersection of the two walls is independent,
since an edge there would give a triangle in the old wall.

### Excluding a single universal point

[UniversalSigns.lean](UniversalSigns.lean) shows that both signs occur
cofinally in I. Write arrows so that a realization k of the new column
in I has k → u. Choose i in I with u → i, complete i → z → u and
choose y → i with z < y. Then z belongs to the old upper class and
y lies in the old wall. Both z and y are blue to k, by the common
target u for z and the common internal wall sign for y. Thus neither
belongs to the new wall. If y were in the new lower class, z would
also be there by the cut, giving the forbidden path y → i → z.
So y belongs to the new upper class.

Given j in I, take k realizing the column on j and u, so j < k.
Take a high old wall point w with w → i and u < w. The sign forces
y < w and k < w. Choose t in I above w by the same square argument
as before. Then j < k < t. The new cut excludes y < t, so y is red
to t and the old wall signs give u → t.

In fact every such z satisfies z → w for every w in the old wall
above u with w → i. The argument for y shows that z < w would force
w below u. In the other direction z < y < u < w gives y < w and
excludes w < z. This yields `universalCompletions`.

[UniversalLimit.lean](UniversalLimit.lean) rules out even a single
universal point (`Frame.noUniversal`). Keep i and y as above.
Choose a high wall point w with w → i and u < w. Then y < w since
y and w have the common target i. Take k in I above w. Now realize
the new column on u and k by t in I. Thus t → u and k < t.
Neither y nor w can be red to t. Indeed, t would point to that
vertex by its sign towards u, giving a directed red path of length
two inside the old wall. So w < k < t implies w < t, and then
y < w < t implies y < t, contrary to the new cut.
Consequently every point of L has some point of H above it, and
by reversing blue every point of H has some point of L below it
(`Frame.upperAbove`, `Frame.lowerBelow`).

[FrameContacts.lean](FrameContacts.lean) shows that the lower points
without arbitrarily high blue successors in H form an independent set
(`Frame.independentNotCofinal`). In fact, for any such x, every finite
sample of its red neighbours in L has common arbitrarily high blue
successors in H. These successors can complete a single fixed edge
between x and the wall (`Frame.cofinalNeighbours`).

To see this, write arrows so that the missing sign at x in L is
incoming. Take i → x in the wall. Among arbitrarily high points w
outside L with i → w, we can require x < w by the common source i.
So w can be taken in the wall. Thus i misses the incoming sign in
the wall. Sufficiently high h with h → i lie in H by the control
lemma. They must be red to x, so x → h. For each tested red neighbour
y of x in L, the edge x → y now gives y < h. The same argument works
with x and its tested neighbours in H. Reversing blue gives the dual
statements for arbitrarily low predecessors in L
(`Frame.coinitialNeighbours`, `Frame.independentNotCoinitial`).

### A return using only two rich sets

Take a sufficiently low l in S.W, hence in P.H. It must lie in Q.L.
Indeed, it avoids Q.W, and if it were in Q.H it would be red to all
tested points of P.L and Q.L by the two cuts. Together these cover
the complement of P.H up to finitely many exceptions. If every finite
sample of that complement had a common red neighbour, it would be
a block. This contradicts `noCofiniteCover`. The dual argument gives
a sufficiently high h in Q.W, hence in P.L and S.H.

Include l in the test for h. Since l < h is forbidden by P, they are
red. Take h < w < l. Now w cannot be in Q.H or S.L, and the test for
h can exclude the finite intersection of the two walls. Thus

    l ∈ Q.L      h ∈ S.H      w ∈ Q.L ∪ S.H

This is impossible by `nestingOfReturns`. In the limiting frame R,
finite samples of R.L have common contacts in Q.L supplied by l, and
samples of R.H have them in S.H supplied by h. Samples of R.W have
them in one of the two sets supplied by w. Each of the three classes
therefore meets Q.L ∩ S.H finitely by `overlap`. Yet the intersection
contains almost all of the infinite wall P.W.

## Reduction to three arbitrary linear orders

[ChainExtension.lean](ChainExtension.lean) proves
`representable_iff_threeOrders`. Fix any linear order I. Representability
of the catalog algebra is equivalent to existence of a nonempty
saturated coded network containing three copies X, Y, Z of I. Within
each copy blue follows the given order. Across copies the red arrows
are all X → Y, Y → Z and Z → X.

The distinction between the original network and an extension matters.

* In the original network, use `nestedTables` and keep three successive
  finite index intervals, one for each chain. All the comparisons fall
  on the red side of the three tables. Reverse the enumeration of a
  finite interval if needed to order its blue edges, and interchange
  two parts if needed to orient the cycle. Before taking the intervals,
  thin the three chains so that each vertex of a prescribed finite set
  sees each chain with a constant label. The three parts also avoid
  that finite set. This proves `finiteOrders`.
* In `extendOrders`, take the ultrapower indexed by pairs consisting of
  a finite subset of I and a finite subset of the original network.
  The ultrafilter contains the indices extending each fixed pair of
  tests. A pair of sequences has the unique label occurring on a set
  in the ultrafilter. Equality is exactly label zero in the quotient.
  A required witness can be chosen coordinatewise wherever its cycle
  holds. Thus the ultrapower again satisfies the full table, and the
  constant sequences preserve all old labels. The three orders are
  now realized simultaneously, disjoint from the old points. Each old
  point sees each entire new part with a single label.

For non-representability it therefore suffices to refute a network
containing these three orders, even if the putative original network
contains many half-graphs. A construction still needs all the witnesses
for every pair in the enlarged network.

[LocalSplitters.lean](LocalSplitters.lean) gives a further restriction
in the absence of a half-graph. In that case three infinite parts
already occur in the original network by `catalogInfiniteOrHalf`.
Choose a red two-step path for every ordered pair of increasing indices
on one part. The intermediate vertices see both other parts entirely
in blue. After thinning, `catalogLocalTriangles` gives on each part
either an induced subdivision of the infinite complete graph, a red
staircase or a red biclique with just its diagonal arrows reversed.
In the last two cases a further chain supplies individual diagonal
completions. In particular every prescribed infinite subset contains
one side of an induced infinite red matching
(`matchingInEveryInfiniteSet`).

### Splitters on arbitrary orders

[OrderedSplitters.lean](OrderedSplitters.lean) strengthens the reduction
without assuming that half-graphs are absent. By
`representable_iff_splitOrders`, one may require on each of the three
orders a splitter tᵢⱼ for every i < j, with xᵢ → tᵢⱼ → xⱼ. The splitters
for one order form a red-independent set and see both other orders
entirely in blue. The label from a third xₖ to tᵢⱼ depends only on
whether k is before i, strictly between i and j, or after j.

Start with three copies of the natural numbers. Choose the paths, thin
the pairs to make their splitters share a colour in a proper six-colouring,
then thin the triples to fix the three labels a, b, c. In an ultrapower,
use the rank of each index in a finite test to transfer these choices to
the prescribed order.

For any nonempty order, `representable_iff_orderDiagrams` gives three
simultaneous diagrams, one for each part. Each is one of the following.

* An induced subdivision of the complete graph, with each edge replaced
  by a directed path of length two from the earlier to the later point.
* Two red-independent sets with cross labels determined by i ≤ j versus
  i > j. The two labels differ and at least one is red.
* A complete red biclique with the arrows on the diagonal reversed.

The extra vertices in each diagram see both opposite parts in blue.
To obtain the alternatives, pad the order at both ends and give each
index a predecessor and a successor. If all three labels are blue, use
the subdivision on the central copy. If consecutive labels differ and
one is red, pair the successor of j with a fixed end point. This gives
the comparison table for a,b or b,c. If all three labels agree in red,
pair j with the adjacent point on the side that reverses its own arrow.

### Comparing separators of the three parts

[SeparatorFamilies.lean](SeparatorFamilies.lean) gives a restriction
on all three families at once. A separator at X has a point of X on
each side in blue and satisfies either Z < u < Y or Y < u < Z, where
the comparisons hold for the entire indicated parts. Define the other
two families cyclically. A splitter whose three position labels include
both 3 and 4 has points of its own part on both sides whenever all
three positions are occupied (`OrderedSplitters.inside`).

If every family is nonempty, the three separations must have a common
direction around the cycle (`RedParts.separatorDirection`). The whole
families are then red-independent and all cross edges follow a single
red cycle (`RedParts.separatorCycle`).

For the obstruction, suppose Z < u < Y, X < v < Z and X < w < Y,
with u, v, w internal at X, Y, Z respectively. Each pair has blue
two-step paths in both directions, so all three edges are red.
Choose x in X below u and y in Y above v. All three vertices are
between x and y. A midpoint on a blue path from y back to x must
therefore see all three in red by the blue square rule, impossible
for a red triangle. Relabelling the parts rules out every mixed choice.
For the common direction, the two-step paths still force all cross
edges to be red, and cyclicity fixes their directions.

[SeparatorIteration.lean](SeparatorIteration.lean) shows that the
direction of separation persists through a second round. Take nonempty
families P, Q, R of internal separators of A, B, C, numbered so that

    C < P < B,    A < Q < C,    B < R < A.

Suppose p < u < t with p,t in P. Then even a single pair q in Q and
r in R with q < u < r is impossible. Choose x in A, y in B below q
and z in C above r. The blue squares

    u < r < x < q < u,    u < t < y < q < u,    u < r < z < p < u

force u red to the triangle x,y,z. Likewise u cannot have members of
Q on both sides. If q < u < q′, choose x above t and y below q. Use
t,x,q and t,y,q for the first two squares and q′,z,p for the third.
The dual argument works for R.

Thus if u sees Q and R entirely in blue, it lies below both, above both
or between them with R < u < Q (`SeparatorStep.trichotomy`). This
applies to an ordered splitter of P whenever both blue labels occur
among the three slots and there is an index in each slot
(`SeparatorStep.ordered`). All second-round internal separators can
be adjoined to their respective original parts simultaneously
(`SeparatorStep.enlarge`). For example if R < u < Q and P < v < R
with v internal to Q, the square u < t < v < r < u forces u red to v.
The same square works with any original point of B in place of v.

[SeparatorRecovery.lean](SeparatorRecovery.lean) gives a test that
excludes both outer positions. Suppose p → u → v with p,v in P and

    x < l < u < h < y,    x → v,    p → y

for x,y in A and l,h in P. The shared arrows prohibit red edges
from u to x or y. Thus x < u < y. Every q in Q is above y and
every r in R is below x. Since u sees Q and R entirely in blue,
R < u < Q follows (`SeparatorStep.recover`).

In particular, let fᵢⱼ be ordered splitters on A with outer labels
3 and 4. Take p = fᵢⱼ and v = fₖₘ in P. If u has members of P
of the form f(b,c) with k < b < c < j on both sides in blue, use
x = xₖ and y = xⱼ in the test (`SeparatorStep.overlap`).
If A is maximal with B,C fixed, then u belongs to A.

Successively adding all possible members to each part makes all
three parts maximal (`RedParts.fullExtension`). This may change the
separator families. Adjoining just the second-round separators
preserves the hypotheses on P,Q,R (`SeparatorStep.stable`), so one
can instead arrange the stated membership conclusion for all such
u while retaining those families.

## Deleting a block leaves an infinite end component

Delete any block A. On the complement B, allow red steps in either
direction and blue steps only forward. [DeletionEnds.lean](DeletionEnds.lean)
proves `catalogDeletion`. Either infinitely many points can reach all of
B, or infinitely many points can be reached from all of B. In the
corresponding direction these points form an end component.
Every nonempty end component contains a directed red path of length two
avoiding any prescribed finite set (`EndComponent.pathAway`).

[DeletionOrder.lean](DeletionOrder.lean) orders the strong components by
inclusion of their sets of predecessors. Between distinct components
every edge is forward blue. The key theorem `orderedEnd` applies to
any such ordered sum of B, with arbitrary nonempty pieces. There must
be a first or last piece.

### Two limiting columns

Suppose there are no end pieces. At most one point of B lacks either
red sign inside B, by `confinedCentre`. Hence directed red paths of
length two exist in arbitrarily high and low pieces. Assign every point
of A a role, sink or source, according to a red sign missing inside A.

[DeletionLimits.lean](DeletionLimits.lean) chooses a high point h with
either prescribed red sign at a point in B. Testing a higher piece
puts h in A. A red neighbour l of h in a sufficiently low piece gives
a return `h < w < l` with w in A. Take simultaneous limits of both
columns h,w and their roles over growing finite tests. The blue
contacts of h lie below it and those of w in B lie above it.

On vertices having a red neighbour in B, the red supports D,E of h,w
are complementary ([DeletionColumns.lean](DeletionColumns.lean)).
For a point c in B take a later point blue to w and a point t above
that later point with either prescribed red sign at c. Then t lies
in A and must be red to h or w by the blue square. This excludes equal
signs in the overlap. For opposite signs the roles are forced. Applying
the same argument to a red neighbour of c and demanding a further
two-red witness rules out the overlap altogether.

### Separating blue cuts

Call t in A free for this pair if it is blue to both columns.
Then `t < h < w`, so every blue predecessor of t in B belongs to E.
[DeletionCuts.lean](DeletionCuts.lean) proves that two free points
of the role of h cannot have separated blue cuts. For example, suppose
h is a sink. A free sink t above a piece up to red sees all of D there
in red. An outgoing red contact of t cannot have a predecessor in D.
The crucial `predecessor` lemma gives such a predecessor for every point
of E, even when the piece is infinite and witnesses in the samples
need not stabilize. Thus t sends red arrows only to D in that piece.
A mixed witness between two free sinks with separated cuts contradicts
this. It follows that w is a source and every sufficiently high or low
sink in A is red to w.

### Comparing roles within each piece

[DeletionClasses.lean](DeletionClasses.lean) calls a contact ordinary
when its sign at the limiting high or low point is the one allowed
inside A. An ordinary contact belongs to every support of that role
and none of the other role. The remaining nonisolated points form the
core. On it every limiting first column gives a proper two-colouring
by membership in its support. Each core point has both red directions
inside the core.

Every cyclic completer of a core edge lies in A and has blue contacts
of both directions in the piece of the edge. Fix one high pair of
each first role. In a sufficiently low tail neither pair has a free
point of its first role with its cut in that tail. On each nonblock
piece there the core must be nonempty. On core edges the possible roles
of a cyclic completer force the two colourings to agree
([DeletionMarkers.lean](DeletionMarkers.lean)).

Finally choose sink completers t and t' in two such pieces in increasing
order. Each is free for some high sink pair omitting its ordinary
contact. The first is also free for the fixed high source pair.
[DeletionExclusion.lean](DeletionExclusion.lean) demands `t' → z < t`.
The two pairs for t exclude z from their first supports. The pair
for t' must include z in its first support and has no free sink
with a cut in this earlier piece. Thus z must be a core point where
the latter support agrees with the fixed source support, a contradiction.

### A uniform radius

[DeletionBound.lean](DeletionBound.lean) proves `catalogDeletionBound`.
There is a single natural number n, independent of the representation
and block, for which one blue direction gives infinitely many roots
reaching every outside point in at most n steps. The proof gives no
numerical value for n.

First obtain one root with a uniform bound. If none exists, take
a counterexample for each bound and form their ultraproduct over an
ultrafilter extending the cofinite filter. The labels have finite range
and witnesses can be chosen coordinatewise, so the resulting network
is saturated. The deleted sets still give a block. Take a root and a
direction from `endExists`. At each coordinate choose a target beyond
the proposed bound for that root. A path to the resulting ultraproduct
point transfers with its fixed finite length, giving a contradiction.

One additional step allows infinitely many roots by choosing extreme
points with a sign forcing them outside the block. With two additional
steps the roots still contain a directed red path of length two after
any finite deletion (`BoundedRoots.notBlock`).

### Short paths after deleting any of the three blocks

[WallPaths.lean](WallPaths.lean) gives explicit bounds for a separated
cover by three blocks L,H,W. Deleting any one of them and any further
finite set leaves a single strong component. In fact the deletion can
be any subset of that union (`Partition.deletionObstruction`).

For deletion of L, choose q high in H outside L, testing both endpoints
x,y and the extra finite set. Take q < t with t red to y. The cut
keeps t outside L and the high test keeps t fresh. The resulting walk
x,q,t,y takes three steps. Reverse blue for H (`Partition.sideBound`).

For W, one choice of four internal vertices works for **all** pairs of
endpoints in a finite test F (`Partition.bridge`). By `finiteSide`, only
finitely many points have an entire signed neighbourhood covered by
W together with F. Choose h high in H and l low in L outside the wall,
testing F and all these exceptions. At the missing sign of h in H, take
a red neighbour u outside W and F. It lies in L. Similarly obtain v in H
red to l. The cut permits a step from u to v, or the two coincide.
Thus the walk x,h,u,v,l,y takes at most five steps (`Partition.wallBound`).

### Seven steps after two other kinds of deletion

The same seven-step bound holds for two further kinds of deletion,
each allowing finitely many exceptions. The deleted set need not
itself be a block.

* [NeighbourPaths.lean](NeighbourPaths.lean) proves
  `neighbourhoodBound` when the deleted set lies in a single red
  neighbourhood up to finitely many points. The centre p can also
  be deleted.
* [IndependentPaths.lean](IndependentPaths.lean) proves
  `independentBound` when the deleted set becomes independent after
  removal of finitely many points.

For the first result, call x above p sparse if it has only finitely
many red contacts below p. The sparse points form a block. Indeed any
sufficiently high red neighbour h of p must be red to x. Otherwise
x < h, and h < v < p gives a new red contact below p by the blue
square. Take a limit of the red neighbourhoods of these h.

Given a starting point x, take a high point h above p that can be
reached in one step from x. To arrange this, choose h with the same
red sign as p at some red neighbour of p and include p and x in the
test. By `finiteSide` one can also avoid the finitely many points
whose neighbours in some red direction are all in the red neighbourhood
of p or in the finite exception set. If h is sparse, follow a red edge
of its missing sign in the sparse block to a fresh point blue to p.
This point is either below p already or has infinitely many red
contacts below p. Thus at most three steps suffice to reach a point
below p. Apply the reverse argument at the target to reach a point
above p. One forward blue or red step joins the two walks.

For the independent set A, put the finite exceptions into F. In one
step reach q outside A and F from the start and dually find r one
step before the target. Use `finiteSide` so each has a red predecessor
and successor outside A and F. Take t low with q → t and h high with
r → h, testing t when choosing h. If either t or h lies outside A
there is a short route through that point. Otherwise t < h by
independence. Take h → l with l < t and then h < w < l. Since the edge between t and w is
red by the square and h,l are red by choice, w and l both avoid A.
Highness of h and lowness of t keep them out of F.

Of q and its two red neighbours, some s satisfies s < h since h
cannot be red to the whole directed red path. Dually obtain j after t
among r and its two neighbours. Then s reaches w in one step and l
reaches j in one step, by the blue paths through h and t respectively.
Reaching s takes at most two steps, as does going from j to the target.

### Restrictions on a single cut

[DeletionSplit.lean](DeletionSplit.lean) considers one remaining cut
C < D after deleting a block A, with all edges between the sides blue.
Use a missing red direction inside A as the role of each point there.
If x in D has a blue successor h in A of role d, there are arbitrarily
low points t of the opposite role in A with label d from x to t and
with a blue successor in C (`Split.recurrent`).

Suppose x and z in D both precede h in blue and the label from x to
z is d. Then x has only role d among its blue successors in A
(`Split.rigidOnly`). Indeed an opposite role would give a low point t
of the same role as h with the opposite label at x. Demand a point p
below t with the missing sign at h, then take h < w < p. The blue
squares force w to be in A and red to t, x and z, with incompatible
red orientations.

When such a role is exclusive at even one upper point, the lower
points having just that role among their blue predecessors in A are
independent (`Split.independent`). Both statements reverse with the
blue order. They leave open whether a nontrivial cut can occur.

### Both roles occur at both ends

[CutRoles.lean](CutRoles.lean) proves `Split.highRole` and
`Split.lowRole` for either role in the deleted block A. Call a point
of A lower if it is below some point of C, and upper if it is above
some point of D. Even after avoiding a finite set F, the lower points
contain a red edge.

Take h high in A above x in D. Choose a red neighbour v of h in D
by demanding red contact with x and the missing sign at h. Choose t
low with the same sign as h at v. Then t is lower and t < h.
Take a neighbour l of h below t of the missing sign at h. It must
lie in C. On h < w < l the point w must lie in A, since the square
through x makes it red to x and w precedes l in C. The other square
through t makes w red to t. Highness of h and lowness of t keep
both w and t out of F. These two lower points have opposite roles.
Apply `Split.recurrent` in the reverse direction and then forward to
obtain both roles arbitrarily high and arbitrarily low.

In fact **every point of A has infinite red degree inside A**. If t
is not upper, choose h arbitrarily high of the same role as t. Again
t < h, and the same construction works since l < t rules out l in D.
For upper points reverse blue. Also A is maximal among blocks, since
each point on either side has contacts of both red signs in A.

Given a pair x,y with no allowed walk from x to y, take D to comprise
all remaining points reachable from x. Every other remaining point
precedes all of D. Thus the degree restriction holds for any block
whose deletion disconnects the graph (`separatingDegree`).

### Every point sees both roles

[CutContacts.lean](CutContacts.lean) first shows that each point x of
D has both red signs inside D. Take h in A with x < h. Demand a point
red to h in the sign missing at h in A, and red to x in the desired
sign. It must be outside A and cannot be in C. Reversal gives both
signs inside C as well.

Any x in D and c in C have a common blue successor h in A. Take a red
neighbour z of c inside C, and demand x < h with the same red sign
from z to h as from z to c. This forces h into A, and c < x < h
gives c < h since c and h cannot be red.

Suppose x sees only role d among its blue successors in A. Any lower
point t of role d is red to x by `forcedCross` in reverse. Choose c in
C above t and take a common blue successor h of c and x as above.
Then t < h since their roles agree. The return through C used in
`Split.force` excludes label d from x to t. Thus **every** such x
has label 3 − d to this fixed t, making the set of these x independent.

[CutExclusive.lean](CutExclusive.lean) rules out exclusive roles.
For every h in A above a point z of D, choose a sufficiently low t
of the same role, so t < h. The return through C gives a lower point
w in A red to t and to every point of D below h. Thus w has the
opposite role to h (`Split.lowerReturn`).

Suppose x in D has only role d among its successors in A. Take z in D
with the opposite red sign from x to z. If z precedes any h in A of
role opposite to d, the return gives a lower w of role d red to z.
But `Only.sign` gives the same red sign from x to w as from x to z,
which forbids a red edge between z and w. So z also has only role d,
contrary to independence. Hence **every point of D has successors of
both roles in A** (`Split.successorRole`), and every point of C has
predecessors of both roles there.

### A separating block bounds the chromatic number

[CutPalette.lean](CutPalette.lean) proves that the points of D
below any h in A form an independent set. Otherwise `rigidOnly`
would force an exclusive role at one endpoint of the red edge.

Take h in A arbitrarily high. On any given finite sample of D the
red neighbourhood of h therefore meets every red edge. An ultrafilter
limit gives a single block meeting every red edge of D. Apply the
reverse argument to C. The union of the two blocks restricted to
their respective sides remains a block, since no red edges run
between the sides. Its complement outside A is independent.
Thus two colours on A, two on the new block and one on the remaining
points suffice for the whole graph (`Split.five`).

Consequently in a six-chromatic representation every ordered pair
outside a block is joined by a path avoiding that block. Suppose the
lengths were unbounded as we vary the pair and the block. Take an
ultrapower along a sequence of examples requiring more than n steps
at index n. A five-colouring there would restrict to one on the
original graph via constant sequences. So the two selected points
are connected in the ultrapower. Transferring this path with its
fixed finite length contradicts the lower bounds (`sixDiameter`).

### Paired red contacts in a separating block

[CutReturns.lean](CutReturns.lean) gives a further restriction for
the four- and five-colour cases. Fix x in D, a sign d and a finite
test F. There are points t and w of A with

    x < w < t,    label(x,t) = d,    role(t) = 3 − d,    role(w) = d.

Here t is low over F and below some member of C. For every tested
g in A below x, exactly one of t and w is red to g. If g has role d
then the label from t to g is d. Otherwise the label from g to w is d.

To see this, first find a point g of role 3 − d below x. Take a red
neighbour y of x in D, then a low point with the same sign at y as x
has at y, choosing the sign to force the required role by recurrence.
It is blue to x, hence below x. Now choose t by recurrence at x,
adding g to the test. Then t < g by equality of roles. Any w on the
return x < w < t lies in A by the cut, and the square through g
forces w red to g, hence of role d. The same square works for every
tested predecessor of role 3 − d. For the other role, g < x < w
implies g < w and then lowness forces g red to t.

### Every point belongs to an end component

[TwoEnds.lean](TwoEnds.lean) proves `Split.noMiddle`. Suppose we have
two cuts S and T of the same complement and x belongs to the upper
side of S and the lower side of T. Call such points intermediate.
Red neighbours outside A stay intermediate.

In the lower side of T, x has arbitrarily high successors of either
role d in A. Choose a neighbour y there with label d from x. Applying
the reversed low return at y gives high h of role d with label d to y.
The common sign at y makes x blue to h, hence below h. Thus every
lower point of S of role d that is red to x has label 3 − d from x.
Otherwise choose such an h above it and apply `Split.force`.

Suppose instead t is an arbitrary point of A of role d with label d
from x. Take a neighbour y of x outside A of this same sign. Choose
h as above, testing t so that t < h. A return gives h < w with w
lower for S, of opposite role and red to x. Hence w has label d
from x. The common sign forces t < w and w < y, excluding y < t.
Reversing both cuts and exchanging their order excludes t < y
as well. But t and y are distinct and blue by the common sign
from x. So no such t exists.

Complete an intermediate red edge to a triangle. The third vertex
cannot be in A, since one of the two labels to it would be its role.
If all three are intermediate, choose a low point in A red to one
vertex. Every red contact with this low point from the triangle
has the same sign, by the first paragraph. Thus the other two
vertices lie above the low point, violating independence for T
in reverse. This excludes intermediate points entirely.

For any three surviving vertices x,y,z, either x can reach y or y
can reach z. Otherwise the two cuts given by reachability from x
and from y would make y intermediate. Thus every surviving point
can reach all others or can be reached from all others (`twoEnds`).

[BlockDiameter.lean](BlockDiameter.lean) transfers this three-point
alternative through the ultraproduct above. If neither route could
be bounded by n in example n, the ultraproduct would satisfy neither
alternative. So some uniform n suffices. Along a path from x to z
take the first vertex from which z is at most n steps away.
If this is not x, its predecessor can be reached from x in at most
n steps. The entire route therefore needs at most 2n + 1 steps.
This applies to **all reachable pairs**, including pairs within
either component of a disconnected complement.

### A separating block meets every red triangle

[CutLocal.lean](CutLocal.lean) calls role d cofinal at x if x has
successors of that role in A arbitrarily high over finite samples.
Every lower point t of role d lies above some c in C. Indeed, demand
a point below t with the missing sign at a different member of A.
It lies outside A and cannot be in D. Apply the reversed return at c
to get arbitrarily high h of the opposite role with label d from h to t.

If x in D sees t with label d, these h can be taken above x, while
`Split.force` excludes cofinality of d itself. Thus the opposite role
is the unique cofinal role at x (`Split.contactRoles`).

For each d, **the points in D without cofinal role d are independent**.
At such a point x choose a lower t of opposite role with label d
from x. The high points h just constructed now have role d. Sufficiently
high ones must be red to x and so complete the red triangle through
x and t. Consequently they lie above any prescribed finite sample
of neighbours of x of sign opposite to d. Each such neighbour has
cofinal role d, proving independence (`Split.independentNotCofinal`).

Cofinality of d alone at x suffices to force any t in A of role d
with label d from x below **every** neighbour y of x of sign d in D
(`Split.contactBelow`). Choose a high h of role d above x and t.
For the return through C use a sufficiently low s of role d with
label 3 − d from x. The resulting lower point w above h is red
to both x and s. The triangle forces label d from x to w. The
common sign gives t < w and w < y, hence t < y.

[CutTriangles.lean](CutTriangles.lean) applies this to a putative
red triangle in D. Fix d. For each vertex x where d is cofinal,
include one neighbour y of sign d in the test. No high point h
of role d over the test can have label d from x, since the previous
paragraph would give h < y. By independence there is at most one
exceptional vertex without that cofinal role. Choose h using
`cofinalNeighbours` there, so it sees the exceptional vertex with
label 3 − d from that vertex too. The triangle now splits between
points of one red sign to h and points below h. Both sets are
independent, which is impossible. The reverse argument applies in C.

[CutSides.lean](CutSides.lean) extends this to **every directed red
cycle of odd length**. Fix a red sign d and call an upper point
exceptional if d is not cofinal there. Suppose x is exceptional and
the label from x to y in D is d. Then y is not exceptional, so a
sufficiently high h of role d sees y in blue or with label d from h
to y. Since x is red to h, the latter would give a red triangle
with two edges of sign d entering y. Thus y lies below h.
No red neighbour of y in D can have cofinal role d, since it could
be put below that same h, violating independence
(`Split.propagate`).

On a periodic walk of sign d starting at an exceptional point,
exceptional and ordinary points therefore alternate. If the walk
has no exceptional point, use a single high h to split a whole
period into two independent classes. Both cases give an even period
(`Split.evenPeriod`). The argument reverses on the lower side.
Consequently a directed red walk of odd period outside a deleted
block guarantees mutual reachability of all surviving points
(`outsideOddPeriod`).

[CutBipartite.lean](CutBipartite.lean) shows that a nonbipartite
upper side requires **both kinds of unique cofinal role**. Suppose
h has role d, lies above some c in C, and has label d from x in D.
Apply the reversed return at c with h in the test. The resulting
arbitrarily high t has role 3 − d and label d from t to h.
Thus x and t have the same sign to h, so t can be taken above x.
This proves cofinality of 3 − d at x (`Split.oppositeCofinal`).

Include a directed red path of length two in C in each high test.
A high h of role d must lie above some vertex of that path, since
it cannot be red to all three. On the rest of the sample the only
possible points with label d to h now have 3 − d as their unique
cofinal role, by `Split.cofinalTest`. Discard those points and
split the remainder by the blue and red contacts with h. An
ultrafilter on finite samples gives two independent classes on the
whole remainder (`Split.partialBipartite`). In particular, if
the sets of points with cofinal roles 1 and 2 are comparable by
inclusion, D is bipartite (`Split.bipartite`). This also applies
to C with the blue order reversed.

This cut argument alone leaves the infinite case unresolved. The
[forest argument](Nonrepresentation.md) uses witnesses across both ends.
