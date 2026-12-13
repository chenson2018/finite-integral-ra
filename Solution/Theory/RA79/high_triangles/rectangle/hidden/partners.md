# Partners of a joint red pair missed in both orders

Let H be high and L low. Use brackets for ordered sampling, the
left probe first. Assume

    [H,L] = >,     [L,H] = <,

and take a coupling on h,w,l with h from H and l from L, h to l
positive red and h < w < l in blue. Write W for the marginal of w.
Choose **any** low reciprocal partner A of H and high reciprocal
partner B of L, with **any** separators S of H,A and T of B,L.
These exist by [pairing](../paired.md) and
[separation](../../parallel/separated.md).

**The following two conclusions hold under these assumptions.**

0. We have [A,H] = +, [B,L] = −, [A,W] = < and [B,W] = >.
1. We have [H,A] = +, [L,B] = −, [W,H] = +, [W,L] = −,
   [L,S] = − and [H,T] = +.

These implications are used for the [exclusion](exclude.md).
Each is proved by a finite test denying its listed entries
simultaneously in a single clause, meaning at least one entry fails.
The second test uses the first. Both allow reversal of the red signs.

## The original columns

The [checker](partners.py) begins with seven columns numbered from
zero in this order.

    H L W A B S T

The mark [H,W] cannot be < because the joint W < L would contradict
[H,L] = >. It cannot be > because the joint H < W would contradict
[H,H] = <. In both arguments sample the H row before the joint pair.
Dually [L,W] is red as well. Sampling W after the joint positive
pair H,L now gives [H,W] = − and [L,W] = + by cyclicity.

We use mixed returns on H,W,L and H,S,A and B,T,L. For the latter
two sample their endpoints first and the separator last. Each gives
the two coupled blue sides independently of the sign between its
endpoints.

For each conditional choice at an ordinary parent point p, choose
a target probe at the indicated end on the prescribed signed red
neighbourhood of p. Such targets exist by the
[extreme point theorem](../../../Returns.lean). Sample q from
the target and use the witness axiom for a middle t, with

    q < t < p   if the target is high,
    p < t < q   if the target is low.

Taking p from the parent probe gives the two marginal columns q,t
in this order, a joint red comparison from the parent to the target,
and both joint blue sides.

* First take the four choices at W, high then low, using signs +,−
  at each end. These give target columns 7,9,11,13.
* Then take opposite-end choices in signs +,− at each parent in
  the list 0,1,3,4,7,9,11,13.

This gives 47 original columns. A return stored as (h,l,w,d) uses
the first and last blue endpoints h,l and the middle w, with red
sign d from h to l. The value `None` omits the separate red test
on the two returns obtained from S,T.

## Bounds on the middles

Each middle is free since a fixed ordinary point cannot lie above
a high sample or below a low sample. Mixed returns cannot reach
either end by [extreme order](../../../Extremes.lean).
For the four choices at W the marginal of t cannot reach the end
opposite the target by applying extreme order to q,t. It may reach
the end of the target. At each of these four columns `far` records
whether it does. If true, apply the end restriction on all entries
into that column.

At any middle D failing end b, if a row sees D and an end-b target
of that row by the same red sign then the target sees D by −b.
Here b = 2 stands for high and −2 for low. This is the
[sign rule](../repeated.md#signs-at-a-middle) from
[signedBound](../../../MiddleBounds.lean), including the case of a
conditional target. At an ordinary point the signed neighbourhood
is linearly blue ordered and the target lies beyond the bound
for D towards b. For a conditional target the comparison with D
passes to the marginal by taking D last. In `marks`, when the
target is one of the four uncertain columns, require its Boolean
to be true. When testing the uncertain end of a middle, require
that middle's Boolean to be false.

## One joint sample with its actual targets

Take ordinary x,y,z from H,L,W **together** on the original
coupling, so x to y is positive and x < z < y. At these fixed
points keep the actual target and middle probes from the first
eight conditional choices, four at z, two at x and two at y,
in their original order. These sixteen further columns give 63
in all. The middle probe with its parent fixed is free as above.
It reaches neither end, by its comparison to the fixed point
and the joint side with the extreme target.

The three ordinary rows and the sixteen further probes can all be
required to have the rows of their respective marginals to the
47 original columns. Indeed for each original column D, the ordinary
set realizing a prescribed entry to D belongs to the marginal.
For a marginal obtained by first choosing p, that set belongs to
the actual probe at p for generic p. This is the
[late sampling argument](../hit.md). The requirements at each of
x,y,z separately hold on a member of its marginal, so all hold on
a member of the original coupling. We do not impose any prescribed
order of sampling among the three points.

## Additional constraints

Use the [sampling tests](../../parallel/turns.md). The function
`last` takes a column after a prescribed pair. The function `joint`
also tests a preceding row. All probe comparisons obey ordered
triangles, including repetitions. Use
[overlap](../../../CrossOverlap.lean) on probe rows for each
original mixed return. This omits the four choices at W and all
fixed-parent returns.

Test 1 uses conclusion 0 on every original mixed return with
specified red sign and blue entries between the endpoints in both
orders. For an endpoint i with joint sign s to the other endpoint,
any reciprocal partner k must send s to i and see the middle by
the blue direction of the end of i. The clauses are guarded by
both misses and both partner hits. The missing partner on the
other end needed to invoke conclusion 0 always exists by pairing.
Test 1 also uses [the opposite-sign implication](../sign.md).
If an end probe misses an opposite-end conditional companion in
sign d, every conditional companion in sign −d receives sign −d.

## Witnesses and reproduction

`TESTS` selects zero-based indices in the following list. Each
entry (i,j,a,b) takes an ordinary witness receiving labels a,b
from the indicated samples i,j.

1. For each original return in order, take the first blue endpoint
   then the last, each with the middle. Use all four pairs of red
   signs in product order with positive first.
2. For x,y then x,z then z,y, list all legal demands in product
   order on +,−,<,>.
3. For each retained choice in order, take first the fixed point
   and then the actual target, each with the actual middle. Again
   use all four pairs of red signs.

Take the probe samples with their generic rows to all 63 columns,
using the stipulated blue side. With a fixed ordinary endpoint
only the other sample is drawn. Test each witness separately against
columns sampled last.

Run `python3 -B partners.py` with standard Python. It reconstructs
the clauses and checks the [certificate](partners.json.gz) by
[unit propagation](../../matching/octahedron.py). The counts give
the test, generated clauses, retained clauses and deductions.

    0 4527126 4913 2136
    1 4528482 5812 2826
