# A mismatch at a conditional companion forces reciprocity

Let H be high, and N a negative conditional low companion of H.
If [H,N] is positive then **[N,H] is red**. This applies with the
signs reversed and with the ends exchanged.

In particular every ordered hit from an unpaired probe to a
conditional companion has the conditional sign. Together with
[the hit theorem](hit.md), this means there is one sign d such
that **every** companion in sign d at that probe receives an
ordered hit in sign d.

## Proof

Assume [N,H] is blue, hence <. Take a mixed return H,W,N on the
conditional comparison. At N choose positive and negative conditional
high companions P,Q. At P choose a positive conditional low
companion R. Let S,T,V be the respective return middles.
The nine initial columns in order are

    H  N  W  P  S  Q  T  R  V.

Take ordinary samples x,y from N,H respectively, with x < y
and both rows generic on the nine columns. At y retain the
actual negative low target U and its middle B used to construct
N,W. Thus [y,U] = −, [y,B] = < and there is a coupling B < U.
Use the [late sampling rule](hit.md), requiring U and B to
have the rows of N and W respectively on all nine columns. These
are finitely many generic conditions on y, compatible with
choosing x first. No comparison from x to U or B is prescribed.

Apply the return-sign rule at B also. Its samples lie above the
ordinary y and have an ordinary upper bound from the joint B < U
by [upperBound](../../MixedSamples.lean). The same rule holds for
the four original conditional choices at this column. Once B
is fixed it is a valid last column for each of their marginal
comparisons. It is nonprincipal since a fixed point cannot lie
below a generic low sample.

Apply the [sampling tests](../parallel/turns.md) without overlap
on these eleven columns. In addition to x,y take four separate
ordinary witnesses, with the signs from the indicated endpoints
to each witness as follows.

| Blue comparison | Signs |
|---|---|
| H < W on the joint side | −,+ |
| T < N on the joint side | −,+ |
| V < R on the joint side | −,− |
| x < y | −,− |

Sample the joint sides with their generic rows on all eleven
columns. Only x,y were fixed earlier.

Run `python3 -B mismatch.py` here to check the contradiction. The
[checker](mismatch.py) rebuilds the clauses and checks the
[certificate](mismatch.json) by [unit propagation](../matching/octahedron.py).
It prints the generated, retained and extra clause counts.

    19929 345 243
