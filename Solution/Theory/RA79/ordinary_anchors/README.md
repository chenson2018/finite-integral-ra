# A fixed ordinary neighbour for an infinite alternating chain

**Computer-assisted result.** In every nonempty representation of 79₈₃, one can choose the blue direction, two ordinary points p,z and a red sign at each point such that both of the following occur beyond every point of the signed red neighbourhood D of p.

* A point of D has the chosen red sign from z.
* A point of D follows z in blue.

The two points and both signs can be fixed before any tests. In particular, given any infinite binary word and any finite set F, a blue chain in D realizes that word from z. Every point on the chain can be taken high over F, meaning that each tested point is red to it or precedes it in blue. This is a necessary condition for representability. It does not settle existence.

In Lean the conclusion is the disjunction of `FixedAnchor M 3` and `FixedAnchor M 4`. [FixedWord.lean](../FixedWord.lean) proves the equivalence with the statement about D and proves the word and ordered-extension consequences. **The case eliminations proving the disjunction are external computations.** The Lean development takes no axiom asserting their correctness.

## Reduction

Call an ultrafilter on the ordinary points high if every condition of being high over a given finite set belongs to it. Low means the same with blue reversed. These ultrafilters are nonprincipal since each point can be tested against itself. A statement about one sample is generic if its truth set belongs to the ultrafilter. At a fixed point x the label towards a generic sample has a unique value. This gives the signed column. Its red positions form the unsigned support. The generic row of a probe is the profile of an ordinary sample on any chosen finite list of columns. Every set of finitely many generic requirements on the same sample is realizable simultaneously. Sampling P first and Q afterwards means requiring the comparison to hold on a P-large set of points, each of which sees that comparison on a Q-large set. The reverse order is a separate constraint.

If two high probes of different supports have the same red sign at p, choose z in one support and outside the other. Sample the two probes alternately. Test p,z,F and all earlier points. A common red sign at p forces blue between samples and highness fixes the direction. This proves the conclusion, as in [FixedAnchor.lean](../FixedAnchor.lean). Suppose therefore that this coincidence fails at both ends.

Each ordinary point has both signs available at each end by [extreme](../Returns.lean) and the ultrafilter lemma. It belongs to one or two supports per end. Two hits have opposite fixed signs, while a unique hit permits either sign by choosing a different representative. Each red edge inside a support fixes the signs of its two endpoints for every representative, by cyclicity. Colour a point by its target for sign 1 at the high end. This is a proper colouring, so [noProperThree](../Four.lean) gives at least four supports. The same holds at the other end.

All extreme supports meet the finite test in [TwelvePoints.lean](../TwelvePoints.lean). For example, if one high support missed the entire test, take a high sample above every tested point, a low red neighbour over the same test, and a blue return from the high sample to the low neighbour. Each test point outside the low neighbour's red neighbourhood lies in the middle's red neighbourhood by the blue square rule. These two blocks cannot cover the test. Thus there are at most 24 supports per end.

Lean uses maps from finite subsets of the base with a fixed ultrafilter containing the upper cones. To obtain the same column as an arbitrary high ultrafilter, at each finite set choose a sample agreeing with all its recorded labels there. This is possible by finite intersection, and agreement holds eventually at each point. Conversely each map gives its image ultrafilter. Equality of signed columns suffices for the support count. In the subsequent generic row calculations we keep all choices of ultrafilter, including different probes with the same column.

## Case analysis

1. [The signed-tail rule](../TailForcing.lean) applies at each end separately. Suppose a high support contains p and misses u with p < u. One entire final segment of a signed red neighbourhood of u lies in the support. By [ThreeHits.lean](../ThreeHits.lean), three ordinary points hit all but one member of any finite list. In the absence of a fixed neighbour, at most seven supports remain.
2. [Seven](../SevenPartition.lean). [SevenRows.lean](../SevenRows.lean) gives a direct proof with two cases. A support contained in another must occur next to it in every row that hits it. Combining this with the rule for three points leaves no seven-support system. An independent [finite check](tails/seven.md) verifies the same bound. The proof in [bound.md](tails/bound.md) also gives a general counting result without enumeration.
3. [Incoming bound](eleven.md). Use the section on overlaps and low incidence counts. A low target receives at most four lines from the high representatives, with a sole target counted twice. [LowEndpoints.lean](../LowEndpoints.lean) checks the degree bound.
4. [Six on both sides](tails/six.md). The rule at step 1 limits the rows to six possible unsigned tables up to renaming. The signed test and projection onto one opposite probe leave just one matrix. [Pairing the tables](incidences/six.md#combining-the-two-ends) excludes all 1,620 possibilities.
5. [Five on one side](allfive/README.md). This excludes five with five and five with six.
6. [Four on one side](allfour/README.md). This argument works for any number at the other end. It uses the lower bound of four there.

These cases exhaust the assumption that the coincidence fails at both ends. They do not specify which end supplies the chain.

## Run the checks

From the repository root, with Python 3.10 or later and GNU C++17 with libstdc++ on Linux, run

```sh
python3 -B Solution/Theory/RA79/ordinary_anchors/verify.py
```

The driver compiles into temporary directories, generates all the inputs from scratch and checks the case eliminations. Keep assertions enabled. The optional `--jobs` argument controls concurrency in the final two stages. The case notes give the expected counts. Build the separate Lean development with `lake build Solution.Theory.RA79.All`.

## Earlier route through incidence graphs

The optional `--graphs` flag also runs the earlier reductions at [nine](incidences/nine.md), [eight](incidences/eight.md), [seven](incidences/seven.md) and [six](incidences/six.md). It checks that the two searches return byte-for-byte identical input for the final six-by-six calculation. The earlier [ten-support exclusion](ten/README.md) can be run separately.
