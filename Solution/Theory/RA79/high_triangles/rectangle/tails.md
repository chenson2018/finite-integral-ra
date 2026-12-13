# Simultaneous red rectangles on a whole signed tail

Fix the blue direction <. The [four-pair theorem](../alignment/fifteen.md)
provides a list of at most fifteen high probes Tᵢ with the following
property. Each low probe N belonging to some separated pair has
a red rectangle with some Tᵢ. That is, some sets in Tᵢ,N have
every pair across them red.

Fix a high H with a reciprocal low partner L. Reverse red if necessary
so [H,L] is positive and [L,H] negative. Suppose a mixed return
from H to L has middle W with [H,W] negative. Then we can choose

* a set Sᵢ belonging to each Tᵢ, fixed simultaneously,
* a set A belonging to H,

such that for **each** x in A, every sufficiently low y with y → x
is red to **every point** of some Sᵢ. Here the threshold for y
can depend on x, and i can depend on y. The requirement on y is
just that it be below a particular point t of the blue chain of
red predecessors of x. The sets Sᵢ may be thinned to blue chains
by [independentMember](../../CommonMiddles.lean), since the listed
probes have reciprocal partners. In particular they meet all high
tests. The probes Tᵢ are independent of H,L,W and of the red sign.
Reversing blue gives the dual result.

This covers the red-mark end of **any** reciprocal pair admitting
no separating middle, by [transfer](transfer.md). It also applies
when another middle separates the original pair.

## Why the sets can be fixed before sampling x

Suppose no such choice works. For every finite test J of ordinary
sets let Sᵢ(J) be the intersection of the sets in J belonging to Tᵢ.
Write P(J,y) if y is red to all of some Sᵢ(J). For generic x in H
there are arbitrarily low y → x failing P(J,y). By the
[signed threshold lemma](../../TailIteration.lean), take a low
probe K(J,x) on such y. The choices for exceptional x do not matter.

Choose an ultrafilter on the tests J containing all extensions of
each finite test. Sample J, then x from H, then y from K(J,x).
The resulting low marginal N forms a joint negative comparison
with H. It obeys the conditional return-sign rule even for middles
chosen after this construction. Indeed, for any middle U bounded
below and with [H,U] negative, generic x has a negative mark at U.
Every low target of such an x with that sign is marked < at U.
This gives [N,U] = <. These joint and mark properties are all the
[transfer calculation](transfer.py) uses for this companion.
A return for the joint comparison exists by the witness axiom.

Consequently N has a separated high partner. Choose a rectangle
between Tᵢ and N with sides B and C. The sampled y belongs to C
generically, while J contains B generically. Then Sᵢ(J) lies in B
and P(J,y) holds, giving the contradiction.

The compactness argument is [uniformTails](../../UniformTails.lean).
It works for a list of any cardinality. The finite specialization
[fifteenTailPartners](../../FifteenPartners.lean) takes the four-pair
test and the conclusion of the transfer step as explicit hypotheses.
The underlying finite calculations are external to Lean.
