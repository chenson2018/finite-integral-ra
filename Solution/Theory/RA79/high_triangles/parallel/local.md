# Separation by every return when both joint signs occur

Suppose H is high and L low. Suppose both ordered comparisons
[H,L] and [L,H] are red and both red signs occur jointly from
H to L. Then **every mixed return with endpoints H,L has a
middle W satisfying [H,W] = < and [L,W] = >**. There is no
hypothesis on other reciprocal pairs. This localizes the
[global return theorem](../rectangle/ambiguous.md).

If the ordered signs are equal this is
[claim 3](README.md). Otherwise fix a return with middle W.
If its marks fail the conclusion, name the ends and reverse
red as necessary so

    [H,L] = +,    [L,H] = −,    [H,W] = −,    [L,W] = >.

Indeed the only possibilities at H are < and −, by the diagonal
and return-sign rules, and at L they are > and +. Both marks
cannot be red since W can be sampled after either joint sign
between H and L.

## Finite verification

Run `python3 -B local.py` here with standard Python. The
[checker](local.py) rebuilds the clauses and checks the
[certificate](local.json) by [reverse unit
propagation](../matching/octahedron.py). The counts of clauses
and additional deductions are

    24967 289

Use the [sampling rules](turns.md) without overlap. The first
eleven columns, indexed from zero, are

    H  L  W  N  V  J  T  K  S  Q  D.

Take a negative conditional low companion N of H. At N take
negative and positive conditional high companions J,K. At J
take a negative conditional low companion Q. Each companion is
immediately followed by its own return middle.

Use the two coupled blue sides H < W and W < L. The positive
contact from H to L in the first return of the checker is
available by ordered sampling. The negative joint contact is
also tested, with any column taken after it and any row before
it. Each comparison only needs its own coupling.

Take ordinary samples x,y from the negative contact with the
generic rows of H,L to the first eleven columns. Retain the
actual negative low target U at x used in forming N. On the
same eleven columns require U to have the row of N. This
only asks that finitely many sets belonging to N belong to
the target chosen at x, which holds at generic x. Append U
at index 11. Check [x,U] = − and the triangles with the
negative comparison x to y against all twelve columns.

Finally take four ordinary witnesses. On each coupled blue side
H < V and V < N require a witness receiving signs +,− and one
receiving signs −,− in the indicated order. Sample these sides
separately with their generic labels to all twelve probes after
U has been fixed. The resulting conflict proves the theorem.
