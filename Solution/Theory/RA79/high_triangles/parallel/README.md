# Equal red signs in the two sampling orders

The [final calculation](extra.md) excludes the possibility that **all**
reciprocal crossings have equal ordered signs. The local restrictions
below continue to apply to individual pairs.

Let H be high and L low. Suppose [H,L] = [L,H] = +, reversing
red if necessary. Use the [sampling and return rules](../strict/README.md).
Here + and − denote the red signs, and < and > the blue directions.
P hits Q when the ordered comparison [P,Q] is red. A joint pair
only requires a coupling, with the specified marginals.

The conclusions below hold also with both ends interchanged.

1. A high probe hitting H has **no joint red contact with L**.
2. Every high probe jointly red to L is hit by exactly one of H,L.
3. In any mixed return h < w < l from H to L the middle W satisfies
   [H,W] = < and [L,W] = >. There is a set in H and a set in L with
   every pair across them red.
4. For a high K jointly red to both H and L, all the possibilities
   are contained in the table below. Joint signs are measured from
   H to K and L to K respectively, with independent couplings.

| Joint signs | [H,K] | [L,K] | [K,H] | [K,L] |
|---|---|---|---|---|
| +,+ | − | < | < | > |
| +,+ | < | − | < | > |
| +,− | < | − | < | > |
| −,+ | − | < | < | − or > |

No finite calculation is needed. In particular, the first claim
means that at a generic l from L, **all** high targets at l of
either red sign miss H. Otherwise choose a hitting target
conditionally on a generic set, fixing its sign by the ultrafilter.
Its marginal is jointly red to L, and still hits H since testing
the ordered label to H takes H last.

## No incoming hit at a common neighbour

The pair H,L cannot have a common ordered hitter or target, even at
an ordinary point. Indeed the two orders on H,L would prescribe
opposite signs on the other edges of the red triangle.

Suppose a high T hits H and is jointly red to L. Sample H after
the joint pair L,T. Since [L,H] = +, both the joint sign from L to
T and [T,H] must be −. Thus H misses T by sampling H before that
pair. Also T misses L by the common hitter restriction.

For a return from a high endpoint to a low one, call [P,W] the mark
of P at the middle. A mark > forces a hit on the high endpoint and
every high probe marked <. A mark < forces a hit on the low endpoint.
A red mark forces the high targets of its sign to have mark > and
the low targets of that sign to have mark <. This applies to
conditional companions too. We use these implications also when
an ordered target itself is one endpoint.

Suppose first that L misses T. Take a return from T to L on the
joint pair.

* The mark at L cannot be < or > since L misses L and T.
  H cannot have mark > since H misses T. So L has red mark −,
  as mark + would force H above the middle.
* H cannot have a red mark since L does and they have no common
  target. Thus H is marked <.
* Take a conditional high companion K in sign − at L. Its mark
  is >, hence K hits T and H. Since [T,H] = − we have [K,H] = +.
  This contradicts [L,H] = + by sampling H after the joint pair L,K.

It remains that [L,T] = −. Choose a conditional low companion U in
sign + at T and take a return from T to U. L misses U by sampling
L before the joint pair T,U.

* H and T cannot have mark > since they miss T. T cannot have
  mark + since this forces U below the middle and hence a hit by U
  on itself. Nor can T have mark − since this forces H above the
  middle. Thus T is marked <.
* L cannot have mark < since L misses U. Neither red mark works,
  since + forces H above the middle and − forces T above it.
  Thus L is marked >.
* This contradicts the ordered triangle T,L,W since [T,L] = >.

This proves claim 1.

## Coverage and signs

Let K be any high probe jointly red to L. Take a mixed return from
K to L. The mark at H cannot be red. Otherwise a conditional low
companion at H in the same sign has mark < and hits L, contrary
to the dual of claim 1.

If H misses K its mark must therefore be <. Now L cannot have a
red mark either. A conditional high companion at L of that sign
would have mark > and hit H, contrary to claim 1. Since L misses
itself it must have mark >, so L hits K. This proves claim 2 by
the common target restriction.

Putting K = H gives the two marks in claim 3. This applies on any
red coupling of H,L. Choose ordinary samples h,l whose comparisons
to W have the specified marks. Then l < h is impossible by sampling
W after both. The samples can also be restricted to opposite extreme
regions over the finite test of [uncovered](../../Extremes.lean),
so h < l is impossible as well. Indeed a test point blue to both
must lie above l and below h. These restrictions are separate
conditions on the two samples and give the asserted rectangle.

For claim 4 suppose K is jointly red also to H. If H hits K,
sampling H before the joint pair L,K forces [H,K] = − and the
joint sign from L to K to be +. If L hits K, analogously
[L,K] = − and the joint sign from H to K is +.
If K hits L, sampling L after the joint pair H,K forces the
joint sign from H to K and [K,L] both to be −. Together with
claims 1 and 2 this gives the table.

## When another high probe hits L in just one order

Suppose K is high, [K,L] is red and [L,K] blue. Claim 2 gives a
hit from H to K, so [H,K] = [K,L] = − by cyclicity. We prove

> Every conditional high companion J of L in sign − satisfies
> [J,L] = +.

Here we still allow reciprocal comparisons of opposite signs.
Consequently for a generic ordinary l from L, **every high target
of l in sign − hits L in sign +**. Otherwise choose offending
targets conditionally. Their marginal would contradict the
displayed conclusion by sampling L last. By the
[signed threshold lemma](../../TailIteration.lean), every sufficiently
high ordinary point receiving sign − from l sends sign + to L.
In fact the line of ordinary points sending sign + to L contains
both signs at l arbitrarily high over finite tests. For the sign +
at l use H, since [L,H] = [H,L] = +. Thus with l fixed we may
choose an increasing blue chain within that line with any prescribed
sequence of signs at l. At each step include the preceding points
in the high test.

### Finite verification

Run `python3 -B conditional.py` here with standard Python. It imports
the alphabet, forbidden triangles and the reverse unit propagation
checker from [aligned.py](../alignment/aligned.py). The output
`14016 6` counts the clauses and the six checked intermediate clauses.

Number H,L,K,J as 0,1,2,3. Use a mixed return with middle 4 on
the ordered hit H to L, with middle 5 on the ordered hit K to L,
and with middle 6 on the conditional contact from L to J.
Take positive and negative conditional low companions of J,
numbered 7 and 9, with middles 8 and 10. In `returns` the sign is
from the high endpoint to the low, while in `children` it is from
the parent to the conditional companion.

Use one more ordinary row y. On the coupled blue side 4 to 1,
sample ordinary endpoints carrying their generic labels to all
eleven probes. This is possible by finite intersection. Both
endpoints send sign + to some ordinary y by saturation. Thus
the two triangles formed by an endpoint, y and a probe sampled
last are legal. These are the two clauses in the loop testing
`a == 1`.

As in [the common-partner argument](../alignment/common.md), check
each column and diagonal, the ordered triangles, triangles through
each coupled pair with a sample before or after it, and the mark
implications for ordered and conditional targets at all returns.
The ordinary row y may occur as a first sample. Impose the five
ordered comparisons at H,L,K and forbid the conclusion [J,L] = +.
The script verifies a contradiction.

### Distinct partners and a diagonal sign pattern

Suppose additionally that L has **no reciprocal high partner with
opposite signs in the two orders**. Every high probe T hitting L
in sign + is then a reciprocal partner with [L,T] = +. Indeed
a one-way hit on L would have sign − as shown above. Also every
such T hits K in sign − by using it in place of H.

At each ordinary l choose a high target T(l) in sign −, and
denote the conditional marginal at L by J. We have [J,L] = +,
so [L,J] = +. For generic l all of the following hold.

* T(l) is a reciprocal partner of L with positive signs.
* l sends sign + to H and to J.
* For generic l' from L, l sends sign + to T(l'). This is exactly
  the preceding comparison with J, by definition of the marginal.

Now choose successively ordinary lᵢ from L subject to these conditions.
At each step require lᵢ to send sign + to every previous T(lⱼ),
and every previous lⱼ to send sign + to T(lᵢ). These are finitely
many generic conditions. Make the lᵢ strictly decreasing in blue
by testing the earlier terms. We obtain distinct reciprocal partners
Tᵢ = T(lᵢ), with

    [lᵢ,Tⱼ] = − if i = j,   + otherwise.

For any finite initial segment choose ordinary tⱼ from Tⱼ realising
all these comparisons, each sending sign + to L. Make the tⱼ
strictly increasing in blue by testing the earlier choices.
Thus the diagonal pattern also holds on pairs of ordinary chains
of any prescribed finite length.

See also [the signs of all low neighbours](neighbours.md). For
each high K hitting L in just one order, its low joint neighbours
are properly two-coloured by the sign received from K. This holds
even with opposite signs allowed on other reciprocal crossings.

## Components when every reciprocal crossing has equal signs

Assume now that no high-low pair is reciprocal with opposite signs
in the two orders. Form the bipartite graph of reciprocal crossings.
Call a component nontrivial if it contains an edge. We have the
following conclusions, without a hypothesis on joint neighbours.

* Each nontrivial component is complete bipartite. Within either
  side of a component there are no joint red contacts.
* Between distinct nontrivial components **all mixed ordered
  comparisons are blue**.
* Suppose T high and L low in distinct nontrivial components have
  a joint red contact. Then all reciprocal partners of T give one
  sign at T and those of L give the opposite sign at L. The joint
  sign from T to L is the first of these signs. No high probe in
  the component of L has a joint red contact with any low probe
  in the component of T.

For the first assertion, consider three consecutive reciprocal
edges H,L and L,T and T,U, with H high. Claim 4 rules out a joint red
contact of H with T since T is reciprocal with L.
Dually L and U cannot be jointly red.

Take a return from T to L. Applying the proof of claim 2 to H,L
with K = T gives H mark <. Dually U has mark >. Thus H and U hit
each other, by the blue triangle rule in both orders. This shortens
any path of odd length at least three by two edges, proving complete
bipartiteness. Independence within each side then follows from
having a common reciprocal partner. In fact, for a return at any
edge of a component **every** high probe in that component has
mark < and every low one has mark >.

For the second assertion, reverse blue if needed and suppose T high
hits L low. Choose H reciprocal with L and U reciprocal with T.
If L misses T, normalise [H,L] to +. Then [T,L] = − as in the
conditional argument above. The finite test below excludes this for
both choices of [T,U]. Therefore L hits T, so T and L belong to
the same component.

For the third assertion let H and U range over the respective
reciprocal partners of L and T. The two orders on T,L are blue.
Claim 2 forces H to hit T and U to hit L. Sampling H and U
separately before the joint pair T,L gives

    [H,T] = [U,T] = joint sign from T to L,
    [U,L] = [H,L] = joint sign from L to T.

Since H hits T, claim 1 on the pair T,U rules out any joint red
contact between H and U. Complete bipartiteness gives the claimed
extent of the exclusion.

### Checking the second assertion

Run `python3 -B components.py` with standard Python. Its output
lists the sign at T, the clause count and the number of intermediate
clauses checked by reverse unit propagation.

    1 7093 1
    -1 16425 9

The roots H,L,T,U have indices 0,1,2,3. Impose the four ordered
comparisons of the reciprocal pairs, [T,L] = − and [L,T] = <.
For all mixed pairs forbid reciprocity with opposite signs.

Use a return on the ordered comparison H to L in both tests. If
[T,U] = +, take negative high companions at L and U. If [T,U] = −,
also use a return on T to U, and take negative companions at H,L
and a positive companion at U, each at the end opposite the parent.
All companions have mixed returns. Check the ordered and coupled
triangles and the mixed return rules as in the preceding calculation.
There are no ordinary witness rows here.

## Number of components

Under the same assumption that every reciprocal crossing has equal
signs, the number of nontrivial components is
[at most six](six.md). This bound uses just the direct parts of the
argument above. Each side of each such component is clopen among
the probes at that end, detected by the mark < for high probes or
the mark > for low ones at a fixed return in the component.

These components cannot supply targets of both signs at both
ends to every ordinary point. See the tests for
[up to three components](three.md), [four](four.md), and
[five or six](large.md). Thus some ordinary point has a sign
and an end for which **every target of that sign at that end
has no reciprocal partner**.

In particular, if all high and low regions need at least five
colours, then there is a mixed reciprocal pair with opposite
signs, by the [two-sign argument](../rectangle/silent.md).
