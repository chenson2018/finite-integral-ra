# One component receives all one-way hits from unpaired sources

Suppose all reciprocal mixed pairs have equal signs in the two
orders. Call a probe paired if it has a reciprocal mixed partner.
Let S be the high probes that are unpaired but hit a paired low
probe, with the high probe sampled first.

**All hits from S to paired low probes have one common sign and
their targets lie in one reciprocal component.** If S is nonempty,
every high probe in that component hits every member of S with
this same sign. Thus S is independent for joint red comparisons.
There is a dual assertion with high and low exchanged.

Suppose in addition that all high and low regions need at least
four colours. By the [incoming crossing theorem](incoming.md)
no unpaired probe hits another unpaired probe across the ends.
Consequently the preceding result applies to all unpaired high
probes sending a crossing, and likewise at the low end.

## Proof

Let H,K in S hit paired low probes L,M respectively, and take
any high partners P,Q of L,M. Write [H,L] = + after possibly
reversing red, and put d = [K,M]. Since H,K are unpaired we
have [L,H] and [M,K] blue. By the
[one-way crossing argument](README.md), P,L have sign − in
both orders, and Q,M have sign −d in both.

Moreover every ordered crossing sent or received by H has sign +.
For outgoing crossings this is the [sign restriction](unpaired.md).
For incoming ones it follows by taking the outgoing hit on L
as the second step of a [one-way path](turns.md), since the middle
probe H is unpaired. The same argument at K gives sign d.

The first finite test excludes d = −. The second test forces
[L,M] and [P,Q] both blue. Swapping the two groups gives blue
in reverse order as well. Hence the two groups belong to the
same reciprocal component as far as P,Q,L,M are concerned.
Indeed for two distinct components the [six-component
argument](six.md) requires at least one of P hitting Q and L
hitting M.

By [complete bipartiteness](README.md) every P on the high
side of this component is a partner of L and M. The one-way
argument gives [P,H] = [P,K] = +. Sampling P before any joint
pair H,K rules out a red comparison between them.

## Verification

Run `python3 -B same.py` here with standard Python. The output
gives d, the number of clauses and the number of intermediate
clauses checked by [unit propagation](../matching/octahedron.py).

    -1 77794 2053
    1 68687 1300

Use the [sampling and witness rules](turns.md) without overlap.
Number H,L,P,K,M,Q as 0 through 5. The ordered crossings H to L,
P to L, K to M and Q to M have return middles 6 through 9.
Add conditional opposite-end companions at H,L,K,M of signs
−,+,−d,d in that order, each followed by its own return middle.
Thus column 11 is the middle at the negative companion of H.

Impose the stated comparisons, absence of partners at H,K and
uniform signs of the crossings they send or receive. For d = +
require at least one of [L,M], [P,Q] red. The ordinary witnesses
in the test have prescribed signs from the endpoints of joint
blue sides. The [certificate](same.json.gz) gives a conflict
in each test.
