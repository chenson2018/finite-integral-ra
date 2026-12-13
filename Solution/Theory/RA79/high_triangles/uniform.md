# A uniform finite test for the three colours

Fix one blue end and write < for that direction. Suppose some high
region U, defined by a finite test, contains no red triangle. Suppose
also that there is a directed ordered cycle G₀,G₁,G₂ of high probes.
Indices are taken modulo three. The [ordered comparisons](ordered/combined.md)
give a partition of the high probes into classes Bᵢ. A high probe belongs
to Bᵢ precisely when Gᵢ₋₁ hits it. A hit means that the ordered entry is
red, with the hitter sampled first. Each Gᵢ belongs to Bᵢ. Each high row
either hits nothing or hits exactly one entire other class. The support
of K consists of the ordinary x for which the eventual label from x to K
is red. We also say that such an x hits K.

We first prove that one finite test suffices to give the same description
of the rows of all sufficiently high ordinary points. It will follow
that there are no empty high rows.

## Each colour is open and closed

Consider the compact space of ultrafilters on the ordinary points
satisfying all the finite high tests. These are the high probes, identified
by their distributions. For a fixed set of ordinary points, requiring it
to belong to a probe is an open and closed condition. This applies in
particular to a prescribed label from a fixed ordinary point, or to a
prescribed ordered label **to** a fixed probe, sampling the variable
probe first. Openness of the colour as defined above requires an argument
because Gᵢ₋₁ is sampled first.

Take K in Bᵢ. Choose j different from i such that K misses Gⱼ, possible
by the description of the rows. Some p hits Gⱼ and misses K, since
Gⱼ₋₁ does so. For generic x from K we have p < x and x misses Gⱼ.
By [tailAbove](../TailForcing.lean), a whole signed tail at x lies in
the support of Gⱼ. Fix the generic sign d. Thus every high probe in
the signed d-neighbourhood of such an x hits Gⱼ.

For each x choose a low probe in its signed (3−d)-neighbourhood, using
[extreme](../Returns.lean) in the opposite direction. Sample x from K
and then l from this low probe. The marginal L of l is low. For each
such red pair choose a return x < w < l and let W be the marginal of w.
These three variables are sampled jointly. For any probe Q write m(Q)
for its ordered label to W, sampling Q first. Use 3 for < and 4 for >
in this argument.

By [boundedMiddle](../MiddleColour.lean) and its dual, W has a fixed
ordinary upper bound and a fixed ordinary lower bound. The two bounds
use w < l and x < w respectively. In particular m(K) is a diversity
label. The following facts apply.

* If m(Q) = 4 and Q is high, then Q hits K by
  [aboveHits](../MiddleColour.lean) applied to x < w. Dually, if Q
  is low and m(Q) = 3, then Q hits L.
* If an ordinary point sees W with red sign a, every high probe in its
  signed a-neighbourhood has mark 4 by
  [aboveMiddle](../MiddleColour.lean). Every low probe in that
  neighbourhood has mark 3 by the dual argument.

If m(K) = d, take a generic x as above. A high probe in its signed
d-neighbourhood hits Gⱼ by the tail and K by its mark 4. These targets
have different colours, which is impossible. If m(K) = 3−d, the very
low probes used to choose l have mark 3 for generic x. Hence m(L) = 3,
forcing L to hit itself. A diagonal entry is blue. We conclude m(K) = 3.

By [someAboveMiddle](../MiddleColour.lean) some high P has m(P) = 4.
It hits K and every high Q with m(Q) = 3. Indeed an ordered blue entry
from P to Q would give a blue cycle by sampling P, Q, W in that order.
Consequently all these Q belong to Bᵢ. The condition m(Q) = 3 gives
an open neighbourhood of K inside its colour. Each colour is therefore
open, and closed since the partition is finite.

## Uniformity for ordinary points above a finite test

For each K in Bᵢ choose an ordinary p in U hitting both K and Gᵢ,
by sampling Gᵢ₋₁. For a fixed p, the set of probes it hits is open.
Compactness of Bᵢ gives a finite list Pᵢ of such points, each hitting
Gᵢ, which together hit every K in Bᵢ. Enlarge the test for U by all
three lists to get a smaller high region V.

Let x belong to V. Suppose x hits exactly one of K and Gᵢ, with K in
Bᵢ. Choose p in Pᵢ hitting K. Both x and p hit the same high probe, so
they cannot be red to each other. Otherwise a late sample in U from
that probe gives a triangle in U. Thus p < x by the enlarged test.
Apply tailAbove to p, x and the missed probe. A high probe Y on the
resulting signed tail hits that missed probe, so it also hits the one
hit by x. But x is red to Y. Sampling Y and then the common target,
both inside U, gives a triangle with x. This contradiction proves

    for every x in V and every K in Bᵢ, x hits K iff x hits Gᵢ.

Each ordinary x hits at least one high probe by existence of high
signed neighbours. In U at most one Gᵢ can be hit, since any two are
jointly red. Thus every x in V hits precisely one entire colour, its
target. Each high probe concentrates on V and on one of these three
targets, so no high row is empty.

## A reverse row must occur

Say a high probe in Bᵢ is forward if it targets Bᵢ₊₁ and reverse if it
targets Bᵢ₋₁. Suppose every high probe is forward. Let x be any ordinary
point hitting K in Bᵢ and missing another probe Q in Bᵢ. A generic
ordinary y from Q lies in V, has target Bᵢ₊₁ and satisfies x < y.
It misses K. By tailAbove, a high probe Y red to y hits K. Since y
hits Y, it belongs to Bᵢ₊₁, so Y is reverse. This contradiction shows
that every ordinary x hits all of each colour that it hits.

No ordinary point hits two entire colours. For such a pair write them
as Bᵢ and Bᵢ₊₁. Choose y from Gᵢ in V with target Bᵢ₊₁ and red to x.
Choose a high probe in the signed neighbourhood of y containing x.
It belongs to Bᵢ₊₁ and so is hit by x. This violates comparability of
same-sign neighbours of y. Thus each ordinary point hits one whole
colour and no other. Colour it by that colour. This is proper on red
edges. Indeed, if red points x,y
had the same target Bᵢ, choose high probes of both signs at x, all in
Bᵢ. The probe of the sign from x to y is hit by y, again violating
comparability. This contradicts [noProperThree](../Four.lean).
