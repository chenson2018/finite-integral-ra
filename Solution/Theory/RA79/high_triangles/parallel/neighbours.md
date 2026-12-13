# Signs at a one-way hit

Suppose H is high, L low and [H,L] = [L,H] = +. Let T be high
with [T,L] red and [L,T] blue. Thus [H,T] = [T,L] = − and [T,H]
is blue by [claims 1 and 2](README.md).

**Theorem.** On the low probes U jointly red to T, the sign from T
to U is unique. It gives a proper two-colouring for joint red edges
between these low probes.

* Positive neighbours have [U,L] = +.
* Negative neighbours have [U,L] and [L,U] both blue.

If no mixed reciprocal pair has opposite signs, every positive
neighbour also satisfies [L,U] red. Only this last conclusion uses
the extra assumption.

Thus there is a set B belonging to T and a finite test F such that
all low points u over F with red neighbours in B are properly
two-coloured by their label to L. All red edges from B to u have
sign + if [u,L] = + and sign − if [u,L] is blue. The value − for
[u,L] does not occur. Indeed a violation on every shrinking B and
increasing F gives a joint pair T,U with a forbidden sign or label,
or two low neighbours of T with a joint red contact in the same
colour. Take an ultrafilter limit over these choices and project the
offending edges separately. Labels at an ordinary point to the fixed
probe L test membership in ordinary sets, so they pass to ordered
labels in the limit.

## Proof

Take any return H,W,L. The marks at H,L are <, > respectively
by claim 3. T cannot have mark > since it misses H. Nor can it
have mark < by the triangle L,T,W. A mark − would force L to have
mark < by the negative hit on L. So the mark at T is +.

For a positive joint neighbour U, sample W after the pair T,U.
The mark at U must be blue. If it were > then H would hit U
by the ordered triangle H,U,W. This is impossible by sampling H
before T,U since [H,T] = −. Hence U has mark <, so U hits L.
Sampling L after T,U gives [U,L] = +. Two such neighbours cannot
be jointly red since they hit L with the same sign.

For a negative joint neighbour U, sampling L after T,U shows that
U misses L. Its mark cannot be < since that requires a hit on L.
It cannot be + by sampling W after T,U. Thus it is − or >.
The first two finite tests below verify the asserted restrictions
on [L,U]. The third excludes a joint red edge between any two
negative neighbours.

## Finite tests

Run `python3 -B neighbours.py` in this directory. It uses the same
[comparison rules and verification by reverse unit propagation](README.md)
as the conditional test there. Output gives the test, clause count
and count of additional clauses checked.

    1 37953 28
    -1 22414 11
    0 56659 28

The roots H,L,T,U have indices 0,1,2,3. Impose the five comparisons
[H,L], [L,H], [H,T], [T,L], [L,T] specified above. All companions
are conditional, at the end opposite the parent, with a mixed
return for each. Their signs below are measured from the parent.
A witness of sign d on a coupled blue side is an ordinary point
receiving sign d from both endpoints, chosen after taking ordinary
samples of the endpoints carrying their generic labels to the
finitely many probes.

* In test 1, use returns on T,U of positive joint sign and H,L of
  positive sign, with middles 4 and 5. Take companions at H and L
  of sign −, at T of sign + and at U of both signs. Forbid all
  opposite-sign mixed reciprocal pairs and deny the conjunction
  [U,L] = + and [L,U] red.
* In test −1, use the same two returns with negative sign on T,U
  and an additional return on T,L of negative sign with middle 6.
  Take negative companions at L,U and a positive one at T. Use a
  witness of sign − on the blue side 5 to 1. Require [L,U] red.
* In test 0 add another low probe of index 4. Require a positive
  joint edge from 3 to 4, exchanging these two neighbours if needed.
  Take negative returns on 2 to 3 and 2 to 4 with middles 5 and 6,
  and a positive return on 0 to 1 with middle 7. Use the marks
  <, >, + at 0,1,2 respectively for middle 7, as proved above.
  Both orders of 1 with 3 and of 1 with 4 are blue by the direct
  argument and test −1. Take negative companions at H,U, a positive
  one at T and both at 4. Use a witness of sign + on the blue side
  6 to 4.

Each coupling imposes its own triangle constraints with another
sample before or after the pair. No simultaneous triple of joint
neighbours is required.
