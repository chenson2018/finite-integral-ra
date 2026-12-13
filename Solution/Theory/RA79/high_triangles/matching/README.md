# A blue matching and a cyclic orientation at equality

Choose any three high probes with pairwise joint red contacts and any
three low probes with pairwise joint red contacts. A joint contact
uses an ultrafilter on ordinary red pairs with the specified marginal
ultrafilters. We can choose each coupling separately. The
[ordered triangle theorem](../ordered_triangle.md) supplies such
triples at both ends, with the extra property that sampling each
triple in order gives a red triangle.

**Matching.** We can pair each high probe with a different low probe
so that all ordinary comparisons on suitable sets at these probes are
blue, directed from low to high. In particular at most six of the nine
high-low pairs have joint red contact.

**Equality.** If there are six such contacts, index the pairs by
0,1,2. After renumbering, every red edge between different pairs is
directed from index i to index i+1 modulo three. This holds for all
joint red comparisons, including the ones within each end. In this
case one can choose the six sets so that all red edges between them
obey the same rule. A pair in contact can also have joint blue
comparisons.

## Matching proof

Draw a three-by-three array recording presence of joint red contacts
across the ends. No row or column is full by the
[common neighbour exclusion](../alignment/common.md). No two rows
have two filled positions in common by the [square exclusion](../square/README.md).
Thus any two rows together have at least two columns available for
blue matches, and all three together have all three columns. This gives
the matching by Hall's theorem, or by the six permutation cases in
[BlueMatching.lean](../../BlueMatching.lean).

In detail, absence of joint red contact means there is a set belonging
to each probe such that no pair across the sets is red. Otherwise
the product filter of the two ultrafilters could be extended to an
ultrafilter on red edges with the required marginals. After a fixed
finite test every blue pair across the ends is directed from low to
high. This follows from [uncovered](../../Extremes.lean), which gives
an ordinary test point blue to both endpoints. The low endpoint is
below this point and the high endpoint above. These arguments and the
permutation step are formalized in `PairSamples.blueMatching`, assuming
the two exclusions.

## Orientation proof

At equality each row has two contacts, so each matched pair consists
of the high and low probes without a joint red contact in that row.
The graph on the six indices is the octahedron graph, with exactly the
edges between distinct matched pairs. Fix an arbitrary joint red sign
on each of its twelve edges. Number the high probes 0,1,2 so that there
are positive arrows from 0 to 1 and 1 to 2. Any orientation of a triangle
admits such a numbering, even if the three arrows do not come from one
simultaneous sample. Number the respective low partners 3,4,5.

[octahedron.py](octahedron.py) excludes every assignment except
the following. The order of the columns is the order of the first
ten Boolean variables in the checker.

| Pair | 02 | 04 | 05 | 13 | 15 | 23 | 24 | 34 | 45 | 53 |
|---|---|---|---|---|---|---|---|---|---|---|
| Sign | − | + | − | − | + | + | − | + | + | + |

Thus every chosen assignment is cyclic on the three matched pairs.
There are only two cyclic orientations on the fixed pairs, differing
on every edge. If a single edge could take both signs, we could change
just that choice, an impossibility. The sets at the six probes may now
be shrunk to enforce the corresponding restrictions on ordinary red
edges. Apply the same product filter argument to each forbidden sign
and intersect finitely many sets at each probe.

## Verification

Run from this directory with Python 3.10 or later. All three checks
use only the standard library.

    python3 -B ../alignment/common.py
    python3 -B ../square/square.py
    python3 -B octahedron.py

The last command regenerates 1,702,123 clauses and checks a subset of
38,835 clauses with 23,938 intermediate deductions. The gzip file
contains the indices of the subset and a list of proposed clauses.
For each proposal the verifier negates its literals and checks for
contradiction by unit propagation before adding it. Finally it checks
for contradiction with no assumptions. Two watched literals per
nonunit clause accelerate the propagation. The certificate needs no
trust in the search that generated it. These three checks are outside
Lean.

The formula uses the [mixed return rules](../alignment/README.md),
with signs +1,−1 and blue directions +2,−2. Choose a return for each
of the six mixed contacts, giving middle probes 6 through 11 in the
order of those contacts in the table. Add both signed conditional
companions at the opposite end for each of the original six probes,
each with its own return. This gives 36 probe columns. Only the first
twelve are used for the additional ordinary rows below.

* Impose the ordered triangle rules and the tests for a probe sampled
  before or after a joint pair. Each matched pair has blue entries
  in both orders. At every return middle a red mark sends ordered
  and conditional targets of that sign to the required blue side.
* For each return apply [the overlap rule](../../CrossOverlap.lean).
  Write A,B,C for any permutation of its three probes. Every ordinary
  point hits at least one of A,B,C. If x hits A,C by d,−d and y hits
  B,C by −d,d, the label from x to y is d. Otherwise there is a red
  witness of signs d,−d from x,y. It misses A and B and cannot hit C
  consistently with both signs. The rule applies also when x and y
  are sampled in order.
* On each joint blue side of each of the first six returns demand
  both common signed red neighbours as in [the square proof](../square/README.md).
  These give 24 ordinary rows. For each ordered pair i,j of distinct
  probes among the first twelve involving at least one middle, take
  two ordinary samples in that order. Demand each of the four red
  sign pairs a,b to a third point whenever allowed by the ordered
  label. These are 408 further rows. Whenever the demand is inactive
  an arbitrary ordinary point suffices.
* The two samples can satisfy all their generic comparisons towards
  the first twelve probes while having the prescribed edge. Use
  ordered sampling for an ordered edge, and the corresponding joint
  sampling for a blue side. For each witness impose the two triangles
  towards every one of these columns, using the same witness row for
  both triangles. The witness also obeys the ordered, joint, return
  and overlap rules as a first sample on the twelve columns. Distinct
  witness demands can use unrelated samples.

Finally the last clause denies the displayed assignment.

## The six supports cover every ordinary point at equality

For each of the six probes its support consists of the ordinary points
that see it in red. The following additional computation shows that at
equality **every ordinary point belongs to at least one support**.
Thus the six supports give a cover of the entire base, including points
that need not be far out at either end.

    python3 -B cover.py

The command checks 962 intermediate clauses on a subset of 2,325 clauses
from a formula of size 130,196. It uses the same unit propagation method
as the [common neighbour proof](../alignment/common.md).

Suppose some ordinary point x misses all six probes. Use the cyclic
signs already proved, with the same six returns across the ends. Add
four probes 12 through 15, a high and a low target of x for each red
sign, positive first at each end. For both low targets add conditional
high companions of both signs and the four corresponding return middles.
The only ordinary row is x, denoted by −1. Use the ordered and joint
triangle rules and all return-sign rules on these rows, including the
ordinary rule that when x sees a middle by a red sign, its chosen high
target of that sign has mark −2 and its low target has mark +2.
These conditions are inconsistent.

By applying the conclusion to a generic ordinary point of any probe,
that probe hits at least one of the six in ordered comparison. Also,
an ordinary point can hit at most two of the three matched pairs.
Otherwise its red signs to three pairwise jointly red probes would
have to be pairwise different.
