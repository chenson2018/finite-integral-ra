# The partners of a target of an unpaired probe

Suppose H is high and unpaired, L low and [H,L] = +.
The [path exclusion](unpaired_path.md) shows L has a
reciprocal high partner. For **every** such partner P,

    [P,L] = −,    [P,H] = +,    [H,P] = <.

All signs can be reversed and the ends interchanged.

## Reduction to three tests

We have [L,H] = < by unpairedness. If [P,L] = [L,P],
then [P,L] = − and [P,H] = + by the
[parallel one-way argument](../parallel/README.md).
Also H misses P since no probe can hit both P and L.

This leaves pairs with opposite ordered signs. The tests below
exclude the indicated combinations.

| Test | [P,L] | [L,P] | Further assumption |
|---|---|---|---|
| 0 | + | − | None |
| 1 | − | + | [P,H] = < |
| 2 | − | + | [H,P] = − |

Once test 0 applies, [P,L] = −. If P hits H, sampling P,H,L
forces [P,H] = +. If H hits P, sampling H,P,L forces
[H,P] = −. Tests 1 and 2 therefore finish the proof.

## Finite tests

Choose any negative conditional low companion N of H. The
[single sign theorem](unpaired_sign.md) gives [H,N] = >.
Every crossing sent or received by H has sign +.
Use initial columns H,L,W,N,V,P,T in this order. Use L as a
constant positive companion of H and take returns H,W,L and
H,V,N. Use [separation](../parallel/separated.md) at P,L to
obtain T with [P,T] = < and [L,T] = >. For the coupled sides
of P,T,L sample P then L then T.

Append conditional companions at the opposite end from each
parent, each followed by its return middle. The lists of parent
indices and signs from the parent are

    0    (1,+) (3,−)
    1    (1,−) (3,−) (7,+)
    2    (1,−) (3,+).

Now choose ordinary x from H with its generic row to these columns.
Retain the actual negative low target and its middle giving N,V,
with the comparisons of N,V to the initial columns, by the
[late sampling rule](hit.md). In test 2 take ordinary y from L with
x to y positive and retain its actual negative high target and
middle with their marginal rows to all preceding columns. In all
three tests take ordinary z from N with z < x. Require y and z,
when chosen, to have their generic rows to all columns fixed so
far. In particular z compares to the actual low target retained
at x. These conditions at y,z are possible since x was chosen
with its generic labels to L,N.

Use the [sampling tests](../parallel/turns.md) without overlap.
Each retained middle is nonprincipal since it lies jointly above
a high sample or below a low one. Use only its joint blue comparison
with the target and its ordinary comparison to its parent sample.
For each tuple (i,j,a,b) of `witnesses` with i nonnegative take a
witness receiving signs a,b from samples on the joint blue side
i,j, carrying their generic comparisons to all columns. For i = −1
take the witness on x,z if its labels are legal there.

The [checker](partner_sign.py) rebuilds the clauses and verifies
the [certificate](partner_sign.json) by [unit propagation](../matching/octahedron.py).
Run `python3 -B partner_sign.py` for the test number, clause count,
count retained and additional deductions.

    0 30362 641 328
    1 44037 649 405
    2 45848 612 370
