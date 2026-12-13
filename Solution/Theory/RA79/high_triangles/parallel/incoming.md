# Crossings into unpaired probes

A crossing means an ordered red comparison from one end to
the other. A probe is unpaired when it has no reciprocal partner.
Suppose H is high, L is low and unpaired, and [H,L] = +.
The conclusions have duals on reversing either colour.

**If H receives no crossing, some low region admits a proper
three-colouring of its red graph.**

In fact suppose instead that all reciprocal crossings have
equal signs in both orders. Then the same colouring conclusion
holds whenever H is unpaired. In particular, if every region
at either end needs at least four colours, **no crossing has
both endpoints unpaired** under this sign hypothesis.

## Two tests on a negative companion

A negative conditional companion N at H is formed by drawing
an ordinary h from H, then sampling from a low probe receiving
the negative sign from h. Take any such N.

First, L sends no negative crossing. Otherwise there is a
one-way path from H through L with opposite signs and the
[two-crossing theorem](turns.md) forces a partner at L.

Test 0 proves the implication

    H receives no crossing  ⇒  [H,N] is red.

Test 2 proves the same conclusion under the hypothesis that
all reciprocal crossings have equal signs, even when H receives
a crossing.

Whenever H is unpaired, the red comparison [H,N] must be
positive. Indeed if H sent both signs then L would have
a partner by the [unpaired probe theorem](unpaired.md). When H receives
no crossing it is necessarily unpaired. This gives the
hypotheses of the next colouring argument in both situations.

## A colouring from two comparisons

The following statement uses no L and no restriction on
other reciprocal pairs. Suppose H is high and unpaired and
[H,N] = + for a negative conditional low companion N at H.
Take a return h < w < n on this negative contact and let W
be its middle probe.

For a low probe G take the first applicable colour.

1. [G,N] = +.
2. [G,W] = +.
3. Neither comparison is positive.

Two probes of either of the first two colours cannot be jointly
red, by sampling the fixed column last. Test 1 rules out a joint
red contact of two probes of the third colour. These are fixed
column tests, so the same colour rule on ordinary points gives
a proper colouring on some low region. Otherwise take ordinary
monochromatic red edges over every finite low test and extend
the filter of such pairs to an ultrafilter. Its low marginals
have the same colour and a joint red contact, a contradiction.

## Verification

Run `python3 -B incoming.py` with standard Python. The output
gives the test number, generated clauses and
[checked deductions](../matching/octahedron.py).

    0 180647 613
    1 294496 505
    2 186429 520

Use the [sampling and witness rules](turns.md). Number H,N
as 0,1 with the middle of their negative return at 4. Every
pair (i,d) in `choices` appends an opposite-end conditional
companion of i with sign d, followed by its return middle.
Every witness uses one joint blue side of a return.

* In tests 0 and 2 take L at 2 and a return middle at 3
  on the ordered crossing H to L. Assume L has no partner,
  L sends no negative crossing and H misses N. In test 0
  forbid all crossings received by H. In test 2 forbid all
  reciprocal crossings with opposite signs.
* In test 1 add low probes 2,3 of the third colour, with a
  joint positive comparison from 2 to 3. Assume H unpaired
  and [H,N] positive. Apply also the
  [overlap rule](../../CrossOverlap.lean) to probe rows.

The [certificate](incoming.json.gz) gives a contradiction in
each test.
