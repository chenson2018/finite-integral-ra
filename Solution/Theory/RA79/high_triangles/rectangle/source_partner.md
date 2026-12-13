# Unpaired sources and paired targets

Suppose no high and low probes have sets forming a rectangle of
constant red sign. Write [X,Y] for the ordered comparison with X
first. A crossing is a red ordered comparison between ends.
A probe is paired if it has a reciprocal partner across ends.
An unpaired probe sends a crossing by the [hit theorem](hit.md).

**Every crossing from an unpaired probe ends at a paired probe.**
If H is high and unpaired, [H,L] = + with L low, then **every**
high partner P of L has

    [P,H] = +,    [P,L] = −.

The sign reversal and the statement with ends exchanged also hold.

## A paired target

First suppose L is paired. Take any high partner P and a return
P,W,L on a joint positive comparison. All reciprocal pairs admit
both joint signs, and by the [return theorem](ambiguous.md) their
returns separate. Now H misses P since P,L have no common hitter.
Thus [H,W] cannot be >. It cannot be < since this would pair
H with L. A positive mark would put L below W by the return-sign
rule. Hence [H,W] = −. Test 0 below gives the two displayed signs.

In particular, every low probe U jointly red to H has a **unique**
joint sign from H. Indeed suppose a negative comparison occurs.
Sampling W after this pair forces [U,W] blue by [H,W] = −. If
[U,W] = > then P hits U by sampling W last. But taking P before
the negative pair H,U would give a red triangle whose successive
signs [P,H] and the joint sign H to U differ. Thus [U,W] = <,
which forces U to hit L. Sampling L after the joint pair forces
the sign from H to U to be negative whenever red, since H hits L
in sign +.

## An unpaired target

Suppose H,L are both unpaired and [H,L] = +. H sends no negative
crossing since sending both signs would pair L by the
[unpaired source theorem](../parallel/unpaired.md). Likewise L
sends no negative crossing by the
[two-crossing theorem](../parallel/turns.md). L must send some
crossing, say [L,M] = +, and M must be paired by the same theorem.
Take any low partner Q of M. The paired target result gives
[Q,L] = + and [Q,M] = −.

Choose a negative conditional low companion N of H. If H hits N,
the sign must be positive. Then H,N are jointly red in both signs.
If N is paired, this contradicts the uniqueness result at H.
If N is unpaired, choose an outgoing crossing at N. Its target is
paired by the two-crossing theorem on the path starting at H,N.
This contradicts uniqueness at N. Thus H misses N.

By [test 0 on incoming crossings](../parallel/incoming.md), H must
receive a crossing from some A. The two-crossing theorem for
A,H,L makes [A,H] positive and A paired. Take a red rectangle for
A and a partner, restricting the low side to points sending + to H.
By [the parallel pair dichotomy](density.md), there is a parallel
pair inside this rectangle. We may therefore take A itself to be
the low member of a parallel pair A,K. Indeed the incoming sign is
preserved, and H misses this new A by unpairedness. The last two
tests below rule out the path A,H,L,M with both choices of the
parallel sign. This proves the assertion.

## Verification

Run `python3 -B source_partner.py` in this directory with standard
Python. The [checker](source_partner.py) uses the
[sampling routine](../parallel/turns.py) without overlap. For each
entry (i,j,a,b) in `witnesses`, sample a joint blue side i,j of a
return with generic comparisons to all columns. An ordinary witness
receives a,b from these points respectively. Use separate witnesses
with the first-sample restrictions. Each extra conditional companion
is at the opposite end from its parent, followed by a mixed return
middle. For each initial reciprocal pair use both joint signs,
one for a return and the other for the two triangle tests on a
joint comparison.

* In test 0 use P,L,H at 0,1,2, with returns on P,L and H,L
  at 3,4 respectively. Add both conditional companions of P,L,
  a negative companion of H and positive companions of the two
  companions of L. Forbid a partner for H and a separator of H,L.
  Deny the two claimed signs together.
* In tests 1 and −1 place H,L,A,K,M,Q at 0 through 5. Take
  returns on H,L and H,A, then K,A and M,L and M,Q. Add both
  conditional companions at each of the six initial probes.
  Impose the parallel sign in the test name at A,K. Forbid a
  partner or a negative outgoing crossing at H and L.

The checker selects a subset of the generated clauses and
checks further deductions from the [certificate](source_partner.json.gz)
by [unit propagation](../matching/octahedron.py). All tests end in
conflict. The counts are generated, retained and additional clauses.

    0 79811 369 146
    1 533944 1159 474
    -1 533944 682 270
