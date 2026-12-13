# A finite outgoing cover of all joint mixed contacts

In any nonempty representation of 79₈₃ there is a finite list of
high and low pairs Hᵢ,Lᵢ such that

* each listed pair has at least one red ordered comparison,
* whenever H is high, L low and they are jointly red, at least
  one of [H,Lᵢ] and [L,Hᵢ] is red for some i.

Here [X,Y] samples X first, then Y. A red value is called a hit
from X to Y. A joint red contact requires only a coupling on red
pairs, so either order of hit suffices. No chromatic hypothesis
is needed. The [bound of fifteen pairs](../alignment/fifteen.md)
is for the smaller problem of covering reciprocal hits.

In fact the list can be chosen so that for one finite test F,
whenever x is high over F, y low over F and x,y are red, some
[x,Lᵢ] or [y,Hᵢ] is red. These labels compare an ordinary point
with a probe drawn after it.

## Four misses are impossible

Let H,L have a joint red comparison of sign d from high to low.
Suppose [H,L] and [L,H] are both blue. Then at least one of these
two statements holds.

* H hits every conditional low companion of H in sign −d.
* L hits every conditional high companion of L in sign d.

A conditional companion in sign s draws an ordinary point from
the parent, then a probe at the indicated end receiving s from
that point. Such choices exist by the extreme neighbour property.
The ordered hit asserted here may have either sign.

Indeed reverse red to take d positive. If both assertions fail,
take N a negative conditional low companion of H missed by H and
K a positive conditional high companion of L missed by L. Take
mixed returns on the original joint contact and the two conditional
ones. The [ordered triangle theorem](../ordered_triangle.md) supplies
a triple with all three forward comparisons red at each end. The
finite test below gives a contradiction using these two triples.
It requires no other misses.

## From probes to ordinary points

Call a probe silent if it misses **every** probe at the other end
in ordered comparisons with itself sampled first. In particular
there is no joint mixed red contact between two silent probes, by
the four-miss result.

[MixedCover.lean](../../MixedCover.lean) formalizes the ordinary
cover from this exclusion.

Index tests by a finite set of ordinary points and a finite list
of pairs with at least one ordered hit, ordered by simultaneous
inclusion. If no test works for ordinary points, choose a red pair
x,y for each test passing the corresponding high and low tests and
missing the indicated opposite endpoints on that list. Take an
ultrafilter containing every tail of this directed set. The two
marginals H,L are high and low, and the chosen edges give a joint
red contact. If H hits some low J, then the pair H,J is eligible
for the list. On the tail including it every x misses J. Since
the ordinary points hitting J form a fixed set, H misses J, a
contradiction. The same argument applies to L. Thus both are silent,
which proves the ordinary assertion.

For any joint red contact H,L, sample its coupling. Both samples
pass the finite test generically, and their comparisons to the
listed probes have the ordered values from H and L. This proves
the stated cover. In particular, after enlarging F by the test of
[extremeOrder](../../Extremes.lean), every low point missing all
listed highs lies below every high point missing all listed lows,
when both points pass their respective tests.

## Verification of four misses

Run `python3 -B limit.py` with python-sat or add `--stdlib` to use
standard Python only. Keep assertions enabled. The counts of
generated clauses, retained clauses and deductions are

    380374 5369 4834

The [checker](limit.py) puts H,L at indices 0,1 with return middle
2. N and its middle are 3,4 and K and its middle are 5,6. The high
triangle occupies indices 7 to 9 and the low triangle 10 to 12.
Take a negative high companion of N, a positive low companion of K
and one negative companion across the ends at each triangle member.
Append each companion followed by its own return middle.

Use the [sampling and witness rules](../alignment/crossing.md).
The contact of H,L contributes a joint comparison only, with no
conditional rule. The two blue sides of each return contribute joint
comparisons. Apply the overlap rule on probe rows. Each tuple
(i,w,r,s) in `extra` uses the coupled blue side between endpoint i
and middle w, sampled with generic labels towards every fixed column.
Take an ordinary witness receiving signs r and s respectively from
the two samples. Its row satisfies both resulting triangle tests
at each column and the general first-sample restrictions.

The [compressed certificate](limit.json.gz) supplies untrusted
indices and deductions. The verifier checks each deduction by
unit propagation under its negation and then checks a final conflict.
