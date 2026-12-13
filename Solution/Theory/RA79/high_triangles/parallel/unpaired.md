# Signs on ordered crossings involving unpaired probes

Call a high or low probe unpaired if it has no reciprocal partner
at the opposite end. Use *crossing* for an ordered red comparison
from a probe at one end to one at the other.

**Conclusions without a sign hypothesis.**

* If an unpaired H sends crossings of both signs, H receives
  no crossings. Every target has a partner. Moreover among any
  two targets receiving different signs from H, at least one
  has a partner with opposite signs in the two orders.
* If an unpaired H receives crossings of both signs, H sends
  no crossings. Among any two sources sending different signs
  to H, at least one has a partner.

Thus in the directed graph of crossings on unpaired probes only,
every vertex with an incident edge is a source or a sink, and
**the signs are constant on each connected component** of the
underlying undirected graph. The source and sink assertion is
the [two-crossing result](turns.md), and the sign assertion
follows by applying the conclusions above at consecutive edges.

In particular, if every reciprocal pair has equal signs,
an unpaired probe sends crossings of at most one sign. This
applies at every target in the [unpaired signed neighbourhood](large.md).

## Proof

Orient blue so H is high. In the first case take low L,N
with [H,L] = + and [H,N] = −. An incoming crossing at H
would give a path with opposite signs by following it with
one of these two. Both edges on the path would be one-way,
so [the first path conclusion](turns.md) forces a partner
at H, a contradiction.

Suppose L has no partner. Then L cannot send a negative crossing
to any high probe K. Otherwise H,L,K give the same contradiction
at L. With these restrictions the finite test 0 below is
inconsistent. Hence L is paired. Reversing the sign names
gives the same conclusion for N.

Now suppose L,N both have only partners with equal signs.
Choose respective high partners P,Q. Their ordered signs
in both directions must be − at P,L and + at Q,N. Indeed,
H hits L and L misses H, so the
[one-way hit rule](README.md) makes the sign from H to L opposite
the common sign of P and L. The argument at N is identical.
These signs lead to a contradiction by test 1.

For the second case take low L,N with [L,H] = + and [N,H] = −.
Again any outgoing crossing at H leads to a path with opposite
signs and a contradiction at H. Suppose L,N are both unpaired.
Neither can send a second sign in its crossings, by the first
case already proved, since H is unpaired. These restrictions
lead to a contradiction by test 2.

## Verification

Run `python3 -B unpaired.py` with standard Python. The output
gives the test number, generated clauses and
[verified intermediate clauses](../matching/octahedron.py).

    0 139230 784
    1 46520 322
    2 100583 189

Number H,L,N as 0,1,2. In test 1 number P,Q as 3,4.
Take a mixed return on each of the two specified crossings
and, in test 1, on each comparison P to L and Q to N.
The first two return middles are 3 and 4 in tests 0 and 2,
and 5 and 6 in test 1.

Apply the [sampling tests](turns.md) without the overlap rule,
again using ordinary witnesses on the indicated joint blue sides.
As there, each conditional opposite-end companion has a return.
For tests 0 and 2 the first six options give both signs at
H,L,N and the remaining numbers denote companions of the
corresponding first six options. Test 1 uses only direct
options, with 2i and 2i+1 giving signs + and − at root i.

In tests 0 and 1 forbid incoming crossings at H. Test 0
forbids partners at L and negative crossings sent by L.
Test 2 forbids outgoing crossings at H, partners at L,N,
negative crossings sent by L and positive crossings sent by N.
The [certificate](unpaired.json.gz) gives a conflict in every test.
