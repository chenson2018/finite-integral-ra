# Parallel pairs on restricted rectangles

Call a pair H,L of high and low probes **parallel** if its two
ordered comparisons are red of the same sign. It is **reciprocal**
if both are red, with no sign requirement.

**Dichotomy.** Suppose A and B belong respectively to high and low
probes, and every pair in A × B is red. Either some subsets that
still belong to high and low probes give a constant red rectangle,
or some parallel pair is carried by A and B. The probes may change.
This applies at arbitrary cofinalities.

## A fact about two-colour matrices

Take infinite regular cardinals κ ≤ λ. Consider a sign matrix
on κ × λ. Write F and G for ultrafilters containing all final
segments on the first and second index sets respectively. Either
the matrix is constant on a product of two unbounded sets, or there
are F,G for which the two iterated signs differ. Here both signs
are read in the fixed direction from the first index to the second.

Suppose the two iterated signs always agree. We first show that
on some unbounded sets C ⊆ κ, D ⊆ λ and for a fixed sign s,
each column in D has sign s on a final segment of C, possibly
depending on that column.

Otherwise, for each unbounded C ⊆ κ every sufficiently late
column splits C into two unbounded sets. Indeed the columns failing
to split are eventually constant along C, so an unbounded set of
such columns would give the assertion by fixing the eventual sign.
Choose λ columns in strictly increasing order. At each stage
require the new column to split every cell determined by any
finitely many previously chosen columns, including the empty list.
Inductively these cells are all unbounded. Fewer than λ tests
are needed at a stage, so regularity gives a common bound.
It follows by extending a filter that **every assignment of signs
on the chosen columns** is the vector of signs obtained by sampling
the first index from some F. Indeed each finite list of tests
holds on an unbounded cell.

There are at least 2^(2^λ) choices of G supported on those
columns. For completeness, identify the chosen set with λ copies
of the set of pairs (u,E), where u is a finite subset of λ and E
is any family of subsets of u. For each X ⊆ λ take the set of all
copies with X ∩ u in E. Every finite pattern of memberships in
distinct such sets holds on λ points. Take u distinguishing the
finitely many subsets X and choose E to encode the desired pattern.
Thus all assignments of memberships extend to ultrafilters
containing all final segments.

For any two distinct choices of G, choose a sign assignment on
the selected columns distinguishing them. The corresponding F
distinguishes the iterated signs when the column is chosen first.
By the assumed agreement it also distinguishes them when the row
is chosen first. Hence the two G give different vectors on the κ
rows. This is impossible since there are only 2^κ such vectors.

We have obtained C,D and s. If κ < λ then unboundedly many columns
in D use one common bound on C, by regularity. This gives a constant
rectangle. If κ = λ apply the result so far with roles exchanged
inside C × D, using increasing enumerations of these sets. On further
unbounded sets, each row is now eventually constant in the second
index with one fixed sign. This sign equals s by the agreement of
iterated signs on ultrafilters supported there. Recursively choose
κ rows and columns, alternating, each beyond all thresholds of
the previously chosen opposite indices, and above its own previous
choices. The resulting rectangle is constant. This proves the
matrix assertion.

## Application to the two ends

Restrict A to a signed neighbourhood of a fixed point in B, choosing
the sign in the high probe. Similarly restrict B using a point of
A and the low probe. These signed neighbourhoods are blue chains.
The restricted sets are cofinal and coinitial in their respective
chains by the end tests, and tails satisfy any given finite end
test by [the signed threshold lemma](../../TailIteration.lean).
Take increasing cofinal and decreasing coinitial sequences of
their respective regular cardinal lengths. Apply the matrix result
to these sequences, transposing if necessary. Every unbounded
subset carries a probe at the required end. Disagreement of the
iterated signs read in the same direction is exactly equality of
the two ordered signs when each is read from its first probe to
its second. This proves the dichotomy.

## Consequences if no constant rectangle exists

Suppose no high and low probes have sets forming a rectangle of
constant red sign. By [the companion argument](split.md), every
reciprocal pair has a separator. By [the rectangle
argument](bridge.md) it has a red rectangle. Both joint signs
occur on each reciprocal pair by restricting sets. Thus no ordinary
point or probe hits both endpoints, and the two endpoints have
no common ordered target, by sampling before or after each joint
sign respectively.

**Every nontrivial component of the reciprocal graph is complete
bipartite. Each side is independent for joint red contacts.
Every separator on one edge separates all edges of the component.
There are at most six nontrivial components.**

First, two high partners H,K of the same low L have no joint red
comparison. Otherwise take red rectangles A × B and C × B for
H,L and K,L, intersecting the low sets. For a fixed joint red sign
on H,K the points of A occurring in such pairs with a member of C
form a set in H. Every such point has one fixed sign to every
member of B by cyclicity, a contradiction. There is a dual assertion.

Suppose W separates H,L and K is any partner of L. Thus
[H,W] = < and [L,W] = >. The mark [K,W] cannot be > since that
would force a hit on H. If the mark is red, take a red rectangle
for K,L and restrict each side to its prescribed mark at W.
The dichotomy gives a parallel pair P,Q with P marked red and Q
marked >. Take a conditional low companion of P in its mark sign.
It is marked < by the return-sign rule, so hits Q by the ordered
triangle rule. This contradicts the dual of
[claim 1 for parallel pairs](../parallel/README.md), since the
companion is jointly red to P. The return-sign rule applies at W
because sampling it after the two endpoints makes it a mixed
return middle.

Thus every other high partner is also marked <. The dual reasoning
propagates mark >, so the marks persist along paths. Any high and
low bearing these two marks form a reciprocal pair. This proves
completeness and hence independence on each side by the preceding
argument. The sides are exactly the end probes with the respective
marks and thus are clopen. Each component contains a parallel pair
by the dichotomy on a rectangle restricted to the two marks.
The [six-component bound](../parallel/six.md) applies even when
other reciprocal pairs have opposite signs.

## Between distinct components

Every ordered comparison across ends between distinct nontrivial
components is blue. Indeed let H,N be a high-low pair in one
component and P,L a high-low pair in another. Take a separator W
of P,L. Suppose H hits L. Then H misses P since P,L have no
common hitter. Thus [H,W] cannot be > by the ordered triangle
with P, and < would put H in the component of L. Hence [H,W]
is red. Now [N,W] is blue since H,N have no common red target.
It cannot be > since that would pair P with N. Thus [N,W] = <,
so N hits L by the ordered triangle with W last. This makes L a
common target of H,N. The other direction follows by exchanging
the ends.
