# A joint red edge cannot escape both sampling orders

Let H be high and L low. If H and L admit a coupling on red
edges, at least one of [H,L] and [L,H] is red. Here [X,Y]
samples X first, then Y.

Suppose instead that [H,L] = > and [L,H] = <. Name the joint
red sign from H to L positive. On that coupling choose an ordinary
middle above the high point and below the low one, giving a
middle marginal W. By [pairing](../paired.md) take a low partner
A of H and a high partner B of L, and take separators S of H,A
and T of B,L. By the [partner restrictions](partners.md) we have

    [H,A] = [A,H] = +,     [B,L] = [L,B] = −,
    [W,H] = +,    [W,L] = −,    [L,S] = −.

## Keeping the actual choices at two points

The first thirteen columns of the [checker](exclude.py), from
index zero, are

    H L W A S B T N V P D J E.

Take negative conditional low N at H, positive conditional high
P at L, and negative conditional high J at A. Use their respective
middle marginals V,D,E. The comparison from parent to companion
cannot have the opposite red sign unless the companion hits the
parent by the [mismatch theorem](../mismatch.md).

Take ordinary x from H, keeping its actual low target U and middle
C for N,V. Then take ordinary y from L, keeping its actual high
target Q and middle G for P,D. Finally take ordinary z from B.
Append U,C,Q,G at positions 13 through 16 in that order. Use the
[late sampling argument](../hit.md).

* Require x,U,C to have the rows of H,N,V on the first thirteen
  columns.
* Require y,Q,G to have the rows of L,P,D on the first fifteen.
  Choose y with x to y equal to [x,L].
* Require z to have the row of B on all seventeen columns, with
  x to z and y to z equal to [x,B] and [y,B].

These conditions use only finite intersections at each step. The
three ordinary samples here are separate from the coupling giving
W. In particular the comparison x to y is blue.

## Verification

Apply the [sampling rules](../../parallel/turns.md) without
overlap. Use mixed returns on H,L via W, on H,A via S, on B,L
via T and on the three conditional choices. For a separator one
can draw the first endpoint, then the second, then the separator.
Also use x < C, C jointly below U, Q jointly below G and G < y.
The fixed-parent argument of [pairing](../paired.md) makes C,G
free and bounded, so conditional marks pass to the three companions
at both of these columns.

Each tuple (i,j,r,s) requests a witness receiving r,s from samples
of i,j. For J,E and Q,G sample their joint blue sides afresh with
generic rows on the seventeen columns. Negative indices −1,−2,−6
refer to the already fixed points x,y,z. Use the witnesses for
x,z and y,z only when the two requested signs are allowed by
the actual comparison. Check each witness against every column
sampled last.

Run `python3 -B exclude.py` with standard Python and assertions
enabled. The checker reconstructs the clauses and verifies the
[certificate](exclude.json) by [unit propagation](../../matching/octahedron.py).
The counts of clauses, retained clauses and extra deductions are

    69109 725 449
