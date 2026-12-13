# A missed companion controls the opposite sign

Suppose H is high and N is a negative conditional low companion
of H with [H,N] blue. Then **every low L with [H,L] = + satisfies
[L,H] = −**. The signs and the ends can be exchanged.

In particular if H sends a positive one-way crossing, H hits every
negative conditional low companion. Also if [H,L] and [L,H] are
both positive, H hits all its negative conditional low companions.
By the [sign theorem](sign.md), if H misses N then every positive
conditional low companion receives a positive hit, so the result
gives its reverse hit and hence a [separator](../parallel/separated.md).

## The two cases

Take a mixed return H,V,N on the negative conditional comparison.
Then [H,V] = +. Indeed neither blue mark is possible, by taking H
before the joint blue sides and using [H,N] = > and [H,H] = <.
A negative mark would force [N,V] = < by the conditional return
rule, contradicting [N,N] = > on sampling N before the side V,N.
Now [H,L] = + gives [L,V] = <. Taking L before the joint blue
side V,N shows that L hits N. If [L,H] = +, sampling L before
the joint negative comparison from H to N violates cyclicity.

It remains to rule out [L,H] = <. By [pairing](paired.md) and
[separation](../parallel/separated.md), take a high partner B of L
with separator T, and a low partner A of H with separator S.
Thus [B,T] = [H,S] = < and [L,T] = [A,S] = >.

## A red path and the fixed columns

Sample y from L and then x from H, giving y < x. Choose a witness
z with x to z and z to y both positive. Its marginal Z is free.
Otherwise a fixed point would send − to H and + to L. Taking
this point before H and then L would violate cyclicity since
[H,L] = +. No end restriction on Z is used.

The first ten columns of the [checker](forced.py) are

    H L W N V B T S Z A

with indices 0 through 9. Take L itself as the positive low target
at a generic sample of H, giving W as its mixed return middle.
Use the original choice for N,V. At Z take positive and negative
low targets, each followed by its middle, in columns 10–13. If p
is the ordinary sample of Z and q the sample of the selected low
target, choose the middle t with p < t < q. The middle marginal
is free because a fixed point could not lie below a generic low
sample. No bounds on these two middle marginals are required.

Next take opposite-end conditional companions in both signs, positive
then negative, at L,N,B,A in that order. Each is followed by its
own mixed return middle. This fills columns 14–29.

## Actual choices on the path

Fix x,y,z on the coupled path above. Retain these choices, in order.

| Indices | Point | Actual probes |
|---|---|---|
| 30 | x | middle against L |
| 31,32 | x | negative low target and middle for N,V |
| 33–36 | y | positive and negative high targets, each with its middle |
| 37–40 | z | positive and negative low targets, each with its middle |

Require x,y,z and every retained probe to have the row of its
own marginal on the thirty fixed columns. These are finitely many
conditions on each marginal, so can be met jointly on the coupled
path by the [late sampling rule](hit.md). There is no requirement
to inherit labels to the new columns.

## Verification

Use the [sampling tests](../parallel/turns.md) without overlap.
The separators give both joint blue sides by sampling them after
the endpoints. Each actual target has its signed comparison from
the fixed point. Its middle has a blue comparison with that point
and a joint blue comparison with the target. Apply the return-sign
rules at mixed return middles, at the separators and at the actual
retained middles by the [fixed parent argument](paired.md). In
particular, a conditional target at Z can be tested against each
such bounded column, by taking the column last after the target.
Neither Z nor columns 11,13 are used as bounded columns.

Each witness tuple (i,j,a,b) uses a **blue** pair. The first tuple
uses the already fixed y < x in the order x,y. The last two use
the fixed x and samples from its middles 30,32 lying above x.
All others sample a joint blue side of a return. Take any newly
sampled points with their generic rows on all 41 columns. Witnesses
receive signs a,b from the indicated points, a legal demand on a
blue comparison. Test each witness separately against all columns.

Run `python3 -B forced.py` with standard Python and assertions
enabled. The checker rebuilds the clauses and verifies the
[certificate](forced.json) by [unit propagation](../matching/octahedron.py).
The counts of generated, retained and additional clauses are

    852761 2661 1513
