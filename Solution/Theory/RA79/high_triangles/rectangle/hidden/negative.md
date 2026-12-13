# A negative companion at a one-way crossing

Suppose H is high, L low, [H,L] positive and [L,H] blue.
The brackets sample the first probe before the second.
Let N be a **negative conditional low companion** of H and
suppose H,N hit one another. Then

    [H,N] = −,     [N,H] = +.

The calculation covers all three other choices of signs. In
particular, it does not assume N is the constant choice of target
on a member of H.

## A coupled red path

Sample y from L, then x from H, so y < x. On this blue pair
choose z with x → z → y, where the arrows are positive red.
The marginal Z of z is free. If z were fixed then generic H
points would send + to that point and it would send + to generic
L points. Sampling H before L with those requirements gives a
red triangle with [H,L] = +, violating cyclicity. We use no end
restriction at Z.

Take any high reciprocal partner B of L by [pairing](../paired.md).
Use [separators](../../parallel/separated.md) S of B,L and T of
H,N. The [checker](negative.py) takes fifteen initial columns
in order, numbered from zero.

    H L W N V B S T Z K D Q E J F

Use the following conditional choices. Each pair of added columns
is the marginal of a target and of a middle. Sample a point of
the parent, then a point of its chosen target probe, and take
a blue middle as indicated.

| Parent | Target | Sign from parent | Blue comparisons |
|---|---|---|---|
| H | L itself | + | H < W < L |
| H | N | − | H < V < N |
| Z | high K | − | K < D < Z |
| Z | low Q | − | Z < E < Q |
| L | high J | − | J < F < L |

L itself works at a generic point of H since [H,L] = +.
Use the choices defining N for the second row. The remaining
targets exist by [the extreme point lemma](../../../Returns.lean).
The middles D,E are free since a fixed point cannot be above a
high sample or below a low sample. Neither D nor E is required
to be bounded. The joint red comparison between L and J implies
that at least one of the two ordered comparisons is red by
[the joint edge theorem](exclude.md).

## Actual targets and ordinary witnesses

Fix a triple x,y,z on the coupling just constructed. Keep the
following actual choices.

* At y let U be the high target and G the middle with y fixed,
  so [y,U] = − and U < G < y.
* At x let P be the low target and C the middle with x fixed,
  so [x,P] = − and x < C < P.

Append U,G,P,C in that order. The rows of x,y,z,U,G,P,C to the
first fifteen columns can be required to equal those of
H,L,Z,J,F,N,V respectively. This follows by the
[late sampling argument](../hit.md). Each requirement at one
of x,y,z holds on a member of its marginal, hence all hold
together on a member of the coupling.

Apply the [sampling tests](../../parallel/turns.md) without
overlap. In `sampling` apply the ordered and conditional sign
rules at W,V,F. In particular the conditional rule applies to
K and Q at Z by taking the fixed column last after each choice
at the ordinary parent point. At S,T,G,C apply just the rule for
ordered entries. The separators reach neither end and the
[fixed-parent argument](../paired.md) makes G,C free and
bounded. The functions `last` and `joint` test a column sampled
after a prescribed pair, with `joint` also testing a preceding row.

Take seven ordinary witnesses. On x,z and z,y use signs −,+ in
the indicated order, legal on a positive edge. On U,G and x,C
use −,+ and −,− on each pair. On P,C use +,+. The probes on
each side are sampled jointly with their generic rows to all
nineteen columns. For x,C use the fixed point x and sample C
with its prescribed comparison to x. Check each witness separately
against all columns.

Run `python3 -B negative.py` with standard Python. The checker
reconstructs the clauses and verifies the
[certificate](negative.json) by
[unit propagation](../../matching/octahedron.py). The counts give
generated clauses, retained clauses and additional deductions.

    94509 1152 509
