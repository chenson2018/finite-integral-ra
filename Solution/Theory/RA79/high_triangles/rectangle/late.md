# Ordered signs at a reciprocal pair without a red rectangle

Take reciprocal H high and L low with no red rectangle on sets in
these probes. Use the signs and the choice of ends in the
[orientation theorem](directed.md), so [H,L] = +, [L,H] = − and H
has the red mark at a mixed return.

1. Every high J jointly red to L satisfies **[L,J] = −**. Hence no
   two such high probes have a joint red edge. This includes the
   positive conditional high companions of L, despite the opposite
   sign of the conditional comparison.
2. Every negative conditional low companion N of H and its return
   middle V satisfy **[H,N] = − and [H,V] = [L,V] = <**.

In particular [L,N] = + by [transfer](transfer.md). Sampling N
after any joint pair H,L shows that **every joint red comparison
from H to L is positive**. Thus some rectangle on sets in H,L
contains only positive red and backward blue comparisons. Indeed,
a negative edge in every choice of sets would give a joint negative
comparison by extending the filter of such pairs. The two extreme
tests exclude equality and forward blue after restricting the sets.

There is also a set B in L and a high region R such that the high
points in R red to at least one point of B form a blue chain. If
every such choice failed, take two red-adjacent points in R, each
red to some point of B. The two points of B need not agree. Taking
an ultrafilter limit gives a joint red pair of high probes, each
jointly red to L. This contradicts the first assertion since a
sample of L taken before the pair has sign − to both.

## Proof

Take a negative conditional low companion N of H and a positive
conditional high companion P of L. The orientation theorem gives
[P,H] = <. The two tests below prove [L,P] = − and the second
assertion. Now any high J jointly red to L is hit by L by the
orientation theorem. If the hit were positive we could choose
P = J by using J itself as the positive target for generic samples
of L. This proves the first assertion.

Fix seven columns H,L,W,N,V,P,T numbered 0 through 6. W uses a
return on the ordered comparison H followed by L. V,T use returns
on the conditional comparisons for N,P. In particular the middle
marginals can be formed by first fixing the parent's ordinary
sample and taking the return against the selected target there,
then averaging these middle probes over the parent.

Choose ordinary x,y from H,L with y < x and with all the following
generic properties. This is possible since the absence of a red
rectangle gives a blue comparison in every choice of sets, and the
[extreme tests](bridge.md) force its direction after restriction.
Require their rows to the seven columns to agree with those of H,L.
As in the [conditional hit proof](hit.md), also impose each of the
following marginal equalities in the corresponding test.

* In the high test keep the negative low target U chosen at x for
  N and its middle B at indices 7,8. Also keep the return middle C
  at x against L at index 9. To the seven original columns the rows
  of U,B,C agree respectively with those of N,V,W. The ordinary
  labels give x to U negative, x to L positive, x < B and x < C.
  There are joint sides B < U and C < L.
* In the low test keep the positive high target U chosen at y for
  P and its middle B at indices 7,8. Their rows to the seven
  original columns agree with those of P,T. The ordinary labels
  give y to U positive and B < y. There is a joint side U < B.

Only the rows **to** the original columns are inherited. The new
middles are nonprincipal and obey the return-sign rule for ordered
targets by the [fixed-parent argument](hit.md).

In each test take an ordinary witness receiving + from x and y.
On the joint blue side L,W take ordinary samples with their generic
rows to every column and a witness receiving + from both. Similarly
use L,T with a witness receiving +,− respectively. Apply the
[sampling rules](../alignment/crossing.md). The high test denies
[L,P] = −. The low test denies the conjunction in assertion 2.

Run `python3 -B late.py` here with standard Python. The
[checker](late.py) rebuilds the clauses, selects a subset and
checks the further deductions in the [certificate](late.json.gz)
by [unit propagation](../matching/octahedron.py). Both tests end
in conflict. The counts give generated, retained and further clauses.

    high 14763 172 123
    low 11331 147 120
