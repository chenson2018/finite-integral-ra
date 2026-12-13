# Red triangles occur arbitrarily far along both blue ends

**Computer-assisted theorem.** In every nonempty representation of
79₈₃, for either blue direction and every finite test, there are three
points passing that test with red arrows cycling between them. The
points are simultaneous in the original representation.

Run the required external calculations from the repository root with
Python 3.10 or later, assertions enabled, and GNU C++17.

```sh
bash Solution/Theory/RA79/high_triangles/verify.sh
```


Fix one of the two blue directions, written <. A high region for a finite
test F consists of those x such that each point of F is red to x or
precedes x in blue. A high probe is an ultrafilter containing every high
region. Write [P,Q] for the ordered label with P sampled first. A hit is
a red entry of either sign. Write P ∼ Q if a joint ultrafilter on red
pairs has these marginals. A hit suffices for this symmetric relation.
We allow a loop if the two marginals of a red pair can agree.

Three pairwise contacts ∼ can use different couplings. Even three
ordered hits going around a cycle need not provide three simultaneous
samples. We distinguish these statements throughout.

## There are three pairwise contacts

This step is now proved in Lean as
[Pentagon.threeContacts](../PentagonApply.lean). Its contact relation
allows an ordered comparison in either direction, or a red comparison
at a shared finite-test index. Each gives the joint ultrafilter used
here by taking the corresponding marginal distributions.

For any high probes G,H with G missing H there is a high probe K with
G ∼ K and K hitting H. If every ordinary point hitting H hits G, take
an incoming hitter of H by [ThreeHits](../ThreeHits.lean). Otherwise
take p hitting H and missing G. Generic x from G then satisfies p < x
and misses H. By [tailAbove](../TailForcing.lean) the support of H
contains a whole signed tail at x. A point on this tail can meet the
same high tests as x. The resulting probe K is high, hits H and is
jointly red with G.

Suppose there are no three pairwise contacts. The preceding fact
implies that adjacent probes hit one another in both orders. Fix H.
Colour ordinary x by whether x hits H. By
[notBipartite](../HighTests.lean) every high region contains a red pair
in a single colour. Taking a limit gives two high marginals G,K in
contact, either both hitting H or both missing H. The former gives
three contacts. In the latter case insert one common neighbour on each
of the missing pairs G,H and K,H. This gives a five-cycle with no chord,
since a chord would give three contacts. See
[threeOrFive](../HighPentagon.lean).

[HighPentagonSplit](../HighPentagonSplit.lean) shows that each row sees
its two neighbours by opposite signs. If the signs agree, the remaining
two vertices have a common high hitter by signed-tail forcing, giving
three contacts. The two signs reduce the five-cycle obstruction to a
table on 17 probes. [MixedSamples](../MixedSamples.lean) constructs
the six low probes and six middle probes. The [finite rules](../PentagonTable.lean)
and [unit propagation certificate](../PentagonProof.lean) exclude the
table by kernel reduction. This use of the five-cycle obstruction
supersedes the separate 25-probe calculation for this application.

## Reduction under the assumption of a triangle-free high region

Suppose there is such a region U. No probe can have a loop. Indeed any
high probe is hit in ordered comparison by some high probe, and sampling
this hitter before the pair gives a red triangle in U. More generally
two probes in contact cannot share an ordered hitter or an ordered
target. Sampling the third probe before or after the pair proves this.

1. [The ordered cycle test](ordered.md) now gives three high probes
   G₀,G₁,G₂ hitting one another around a directed cycle.
2. [The colour calculation](ordered/combined.md) and
   [uniformity argument](uniform.md) partition high probes into three
   colours Bᵢ. Every high probe has a type ij with i ≠ j. It belongs
   to Bᵢ and hits precisely Bⱼ. The cycle gives 01,12,20. At least
   one reverse type also occurs.
3. In fact all six occur. Whenever ij occurs, take k distinct from
   i,j. Choose p hitting a fixed probe of colour k and missing a
   given probe of type ij, by sampling a cycle probe with target k.
   Generic x of type ij is above p and misses the chosen colour-k
   probe. A high probe on the resulting signed tail at x hits that
   probe and is hit by x. By uniformity for ordinary points it has
   type jk. Iterating on a reverse type supplies the other two.
4. The signs dᵢⱼ between types ij and ji are well defined and opposite.
   The [transitive sign check](transitive/README.md) proves this and
   eliminates the case where the signs linearly order the three colours.
   Thus we can name the colours so that d₀₁ = d₁₂ = d₂₀ = 1.
5. [The mixed return calculation](marks/README.md) determines the label
   of every high probe towards the middle of a return constructed by
   sampling a high point and then a low red neighbour of either sign.

6. [The cyclic sign check](cyclic/README.md) uses both signs in step 5.
   It retains 72 possible profiles of the labels of a single ordinary
   point to the six types. Adding three fixed middle columns gives 255
   profiles. Checking witnesses leaves 48. Fixing one ordinary point
   and checking the witnesses again rules out every remaining profile.

This contradicts the initial assumption on U and proves the theorem.
The [alternative profile calculation](masks/README.md) uses canonical
returns alone for a different reduction. It is optional here.

For example one may take an infinite sequence of triangles, requiring
each to pass the original test and all points of the earlier triangles.
This controls the blue direction between triangles. Red edges between
them are still possible. The [stronger ordered theorem](ordered_triangle.md)
allows the three probes to be sampled successively, with new finite
tests at each step.
