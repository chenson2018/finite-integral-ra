# Bipartite ordered high comparisons with one full side are impossible

Choose a blue direction as < and call the other >. Use labels 3 and 4 for
these, and signs 1 and 2 for the red directions. The claim holds for either
end of any putative nonempty representation of 79₈₃. The proof includes
19 initial unsatisfiability checks and a final table calculation in [check.py](check.py). They use Python
3 with `python-sat` and do not require any input tables. Run

    python3 -B check.py

The checked implication uses SAT solver answers directly. It is not a Lean
formalization. With python-sat 1.9.dev27 and Glucose 4.2 the run here took
about 14 seconds. CaDiCaL 1.9.5 gave the same final table.

## Hypothesis and notation

An ordinary point passes a high test F when each member of F is below it
or red to it. A high probe passes each finite test generically. Low probes
use the reverse order. We use ultrafilter language, so a property that holds
generically for every high probe holds throughout some high region, meaning
the set passing one finite test. Otherwise a choice of counterexample for
each test gives a high probe of counterexamples. The same compactness
argument works on pairs or tuples with increasing tests.

Write [X,Y] for the ordered label obtained by sampling X first and Y
second. We also allow X to be an ordinary point. A hit is a red label in
this order, and the support of Y is the set of ordinary points hitting Y.
A joint label may instead be given by a coupling of the probes. It can
differ from either ordered comparison.

Suppose all high probes fall into two nonempty sides L,R. Assume every
R probe hits every L probe and every same-side pair misses in both
orders. An L probe may miss even all of R. We will derive a contradiction.
The [reduction to this case](weak.md) starts with any bipartition.

We use [nonbipartiteness on ordinary points](../../HighTests.lean),
[tailAbove](../../TailForcing.lean), [internalTests](../../HighTests.lean)
and the mixed middle rules from [MiddleColour](../../MiddleColour.lean)
and the [transitive sign check](../transitive/README.md). Each ordinary
point has both signed targets at each end, by choosing
[arbitrarily extreme points](../../Returns.lean) in either signed
neighbourhood.

## Uniformity on one side

The side of a probe can be read by testing its ordered label towards one
fixed L probe. Use this test also to assign sides to ordinary points,
so each high probe concentrates on its side. For any ordinary x, all its
high targets of sign d lie on one side. Two on opposite sides would give
a forbidden red triangle by sampling the targets in order after x. Say x
is pure if both signs have targets on the same side, and split otherwise.

There is a joint red pair on one side, since otherwise some high
region has a proper two-colouring by the sides. If there is no
joint red pair on L, every L probe is full by the missing-probe
argument in [the reduction](weak.md). In that event we can interchange
sides. Thus take a joint pair X,Y on L with sign d. Every Z in R has
[Z,X] = d and [Z,Y] = 3−d by sampling Z before this pair. No two R
probes can be jointly red, since they hit X by the same sign and one
can sample X after the pair. After imposing a finite test, R points
are independent. They hit no R probe, since such a hit would supply
an ordinary red edge in R in that region. In particular they are pure.

Every R probe generically consists of ordinary points hitting every
L probe by the finite subcover argument in [the reduction](weak.md),
using X,Y. Now take an L probe P concentrating on pure points. Its
generic points must have both signs targeting R. Otherwise both high
conditional companions are on L. Sampling a fixed R probe before P
and either companion gives inconsistent signs towards P. Also P must
hit every R probe, since a miss would give a conditional companion
on L by the missing-probe argument. For any fixed R reference take
the sign to it from P. Finitely many pure ordinary p with that sign
cover R by their hits. A generic sample x of P is above all these p.
A miss to a probe Z in R would therefore force one sign at x whose
high targets all hit Z by `tailAbove`. This is impossible since
both signs target R. Thus after enlarging the test every pure point
hits every opposite probe.

Call the pure high L points A, and the pure high R points B. A high
split point is on L and has type C_d when its sign d goes to L and
sign 3−d goes to R. Each high probe concentrates on one of these types.
For each probe
T of type C_d the conditional companion of sign d is on L. Sampling
any R probe Z before the pair shows [Z,T] = d.
A split type occurs arbitrarily high. Otherwise two high L points could
never be red, since each hits every R probe, and choosing an R target
of the first with the sign of the edge would violate cyclicity.

Two ordinary rules will be useful.

* A split point sending sign d to L misses every C_d probe. A hit would
  have sign d. Sample an R target of the point by 3−d, then the C_d
  probe. The R target hits the latter by d, in violation of cyclicity. An ordinary point hitting all L sees each
  C_d by sign d. Sample a point from C_d and then one of its high
  sign-d targets, which is on L. The ordinary point hits both, forcing
  the sign. Since at least one split type occurs, a point hitting all
  L must therefore be pure.
* An ordinary point hitting all L is red to any point hitting all R.
  A blue edge has a common red source. A high probe in that same signed
  neighbourhood of the source must be missed by both endpoints.

## Mixed middles

For a joint return h < w < l from a high probe H to a low probe K,
write W for the middle marginal and m(X) = [X,W]. This marginal is
nonprincipal and has ordinary bounds in the generic sense. Mark 4
implies a hit to H and mark 3 a hit to K, by excluding blue cycles.
By `someAboveMiddle` there is a high probe with mark 4. It hits every
high probe of mark 3 by the same blue triangle test, so a high mark 3
requires the side of H. A high mark 4 requires the opposite side.

If an ordinary point has red mark d, all its high targets of sign d have
mark 4 and all low targets of sign d have mark 3. This follows by
comparing in the signed neighbourhood, using the ordinary bounds on W.
It passes to ordered comparisons by sampling the point first. It also
applies to conditional targets. For example, if a low probe of sign d
is chosen for each generic point of X, then m(X) = d forces mark 3 on
the low marginal. Each conditional probe has that mark, which is read
by sampling W last. This remains valid for W formed using that very
coupling.

## The three high types

For T of type C_d take a mixed return with H = T and a conditional
low target of sign 3−d. Then m(T) = 3. Indeed mark 4 is impossible on
its side, mark d would send its high sign-d targets on L to mark 4,
and mark 3−d would give m(K) = 3, implying a diagonal low hit.

Every ordinary b hitting all L has mark 4. Both its signs target L,
so red marks are impossible. Also [b,T] = d, and the joint sign
from T to K is 3−d. Thus b misses K by cyclicity, ruling out mark 3.
It follows that generically t from T is above no such b, simultaneously
for all b. Indeed b < t would contradict m(b) = 4 and m(t) = 3.
The same exclusion holds for A points by the second ordinary rule.
Consequently there is a high region U on which no R point is below
an L point.

There is a smaller high region V for which every common blue successor
of an opposite-side pair in V belongs to U. Otherwise take a limit of
failures, obtaining high marginals X,Y of opposite sides. No high probe
hits both, so there is a high region consisting entirely of ordinary
points missing at least one of X,Y. By `internalTests` take a finite
test F inside that region forcing membership in U. Generically the
two endpoints x,y of the failure pass F, and no f in F is red to
both x,y, since we can test the two marginal labels simultaneously.
A common successor t outside U would fail at some f. Equality t = f
is impossible, and t < f forces both red edges, a contradiction.
Every such successor is on R since it lies above an R point.

If x of type A occurs in V, it is red to a B point there, so they
have a common blue successor. This successor is B, contradicting
the second ordinary rule for x. Thus L now consists of split points.
Both C₁ and C₂ must occur arbitrarily high, since a split point has
a target on L and misses its own split type.

Fix x of type C_d in V. It hits an R probe but also misses some R
probe. To obtain a miss, take any finite test E and replace it by F
inside U forcing E. Choose y in V from the R probe hit by x, red to
x and passing F. A common successor t is on R in U. Every L member
of F is red to or below t by the orientation in U. Every R member
of F is below y and therefore below t by independence on R. Thus t
passes E and x < t. Taking a high limit gives the required miss.

## Ordinary profiles

For each ordinary point record the set of labels it has to high probes
of each type. The generic profiles, in the order C₁,C₂,B, are now

| Type | C₁ | C₂ | B |
|---|---|---|---|
| C₁ | 3 | 1,3 | 2,3 |
| C₂ | 2,3 | 3 | 1,3 |
| B | 1 | 2 | 3 |

A generic sample from C_d misses at least one C_(3−d), by testing
one such fixed probe. Each label listed in a cell must actually be
attained. In code, types 1,2,3 mean C₁,C₂,B respectively.

The function `valid` enumerates the allowed ordinary profiles using
the single side per sign and the first ordinary rule. The function
`edge` bounds labels on pairs x,y of such profiles. On a red edge
of sign d, y misses every probe hit by x by d, and conversely with
sign 3−d. On x < y, if in one type x hits a probe missed by y then
the tail lemma forbids y being pure with targets on that type's side.
The test `loss` detects this when x hits all probes there and y misses
some, or y misses them all and x hits some. The second ordinary rule
also forbids a blue edge.

The bit sets `A[i][d]` bound possible target profiles in direction d
from profile i. Every ordinary edge has every legal triangle witness.
Also every point has all four labels to other points and every label
listed in its profile must occur to the appropriate generic profile.
The function `prune` removes violations. In `rooted` we condition on
one point of a given profile, record also the label from it to every
other point, and apply the same rules with the additional triangle
constraints. Its own decorated profile has label 0, denoting equality.
Only generic targets with a label allowed from this root can witness
the entries of a profile. Every actual point remains represented at
each step, so deletions at the root are valid globally for that profile.

## Finite SAT checks

Each query (i,j,d) tests two ordinary points x,y of profiles i,j
with label d from x to y. The lists at the bottom of the checker are
only proposed exclusions. The solver must refute every one. Reversing
the red signs also swaps C₁,C₂, so the reflected exclusions are valid.
Each round uses the table from before that round. Between rounds we run
the two pruning routines to stability.

The probes in `instance` are constructed as follows.

* Always take one high probe of each type. For C_d, take also a
  conditional high target of sign d, necessarily of type C_(3−d).
* In round one also take separate high representatives for every
  label in every cell of x and y containing a red sign, including the
  blue labels of these cells. At most nine representatives are needed
  in any listed query. Unused slots may be arbitrary highs.
* In rounds two and three instead take a high and a low target of
  each sign for each of x and y.
* For every primary probe in these steps, excluding the extra
  conditional high targets in the first step, take both signs of
  conditional targets at the opposite end. Choose a return middle
  between the high and low sample in each coupling.

The ordinary pair and all probes receive profiles `f`, using generic
values for probes. Each high probe receives a type `k`. Variables
`e` encode the ordinary edge, the labels from ordinary points to probes,
and all ordered comparisons. Earlier profile bounds apply to every
such pair. When the last probe is high it cannot receive label 4. When
it is low it cannot receive label 3. Self comparisons are blue by taking three successive samples.
Ordered high comparisons follow the two sides and the signs in the
generic table, allowing the blue miss 3 from C_d to B. Every ordered triangle is legal, including repeated
probes with fresh samples.

For a pair with a specified coupling use the actual joint label to
restrict the profiles and compare it with any third probe sampled
before or after the pair. Different couplings impose no requirement
to use their joint labels in one common tuple. For a conditional high
target, its type and sign occur in the parent profile by construction.
Finally the mixed middle rules above constrain every middle, including
comparisons involving conditional targets of other couplings.

## Two fixed columns

The successive numbers of surviving profiles are 26, 24, 8, 8.
Fix d and write e = 3−d. Two consequences checked for each sign are

* Every sign-d neighbour of an ordinary point with generic C_d profile
  has a high target of type B by d.
* Every common sign-d neighbour of ordinary points with generic C_d
  and C_e profiles sends both signs exclusively to B.

For d = 1 the first list is 4,10,25 and the common list is just 10.

Choose a high P of type C_d. At generic p in P choose a low target
K(p) of sign d. At an ordinary k choose a high target of sign d,
of type B whenever possible. This last choice is a fixed function
of k. Sample p, then k in K(p), then its chosen high target. Write
K for the low marginal and H_d for the final high marginal. Given p,
write H(p) for the high marginal of the last two steps. For generic
p, H(p) is of type B by the first list, so H_d also has type B.
Both K(p),H(p) and K,H_d are joint red pairs of sign d.

**Every high probe Y of type C_e misses H_d.** Otherwise its hit has
sign d. Choose y from Y first, of generic C_e profile, missing P,
and seeing H_d by d. Then take p from P of generic C_d profile with
y < p and [y,H(p)] = d. This last requirement is valid because y is
now fixed. Choose an ordinary common sign-d neighbour z of p,y. It
misses K(p) by the common sign from p and misses H(p) by the common
sign from y. At a mixed return from H(p) to K(p), its mark must
therefore be red. High targets of that sign at z must hit H(p), but
the second list puts them all in B. This is impossible.

Take a mixed return from H_d to K with middle W. The mark of every
C_e probe is e. Indeed mark 3 requires the side of H_d, mark 4
requires a hit on H_d, and sign d sends a high B companion to mark
4. Every C_d probe now has mark 4 and hits H_d by e. Mark 3 is
again impossible, sign e would send a B companion to mark 4, and
sign d would send a C_e companion to mark 4. At any ordinary point
a red mark r forbids r in the C_e cell of the profile, since all high
r-targets must have mark 4. This applies also to generic profiles.

## Final table

In `instance(False, final=True)` construct both columns as above
using the first available fixed C_d probe for P. Add both conditional
steps, a mixed middle on the second step and both usual low companions
with returns at H_d. Impose the ordered labels, marks and cell exclusion
just proved. These two columns and their middles can be kept fixed
throughout. The extra targets for ordinary points can vary with the
query.

In `finish` decorate each ordinary profile by its labels to H₁,H₂.
Reject a decoration or a pair with a specified edge only if the formula
is unsatisfiable or an earlier constraint fails. The single-point test
can include an arbitrary second distinct point. The final 1,076 queries
leave 27 decorations before pruning. The generic decorations on C₁,C₂,B
are respectively (2,3), (3,1), (3,3). With these as the required generic
targets, the same witness and rooted pruning leave no ordinary profile.
This contradicts nonemptiness.
