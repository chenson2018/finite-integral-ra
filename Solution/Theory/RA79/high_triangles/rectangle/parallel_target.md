# Separation from every ordered target of one sign

Let H be high and let L be a negative conditional low companion of
H with [H,L] = [L,H] = +. Take **any** low Q with [H,Q] = +.
Every mixed return with high and low marginals H,Q and middle W
satisfies

    [H,W] = <,    [Q,W] = >.

In particular Q hits H and the pair is [separated](bridge.md).
The joint sign used for the return is arbitrary. Exchange the ends
and reverse red to obtain the following instance. If P is a positive
conditional high companion of a low L and both [L,P] and [P,L]
are negative, then **every high H with [L,H] negative is separated
from L by every return on that pair**.

Under the original hypotheses, all positive conditional low companions
of H are separated from H. Indeed each is hit by the
[sign theorem](sign.md) because the negative companion L receives
the wrong ordered sign. For ordered sign + use the result above,
and for ordered sign − use [opposite mismatches](crossmark.md).

## Proof of the main assertion

Fix the first four columns H,Q,W,L in that order. Add five
conditional companions with their return middles, each companion
followed immediately by its middle. Number from zero. The parent
indices and signs, measured from each parent, are

    (1,+) (1,−) (3,−) (6,+) (8,+).

Each companion is taken at the end opposite its parent. This gives
fourteen fixed columns.

At an ordinary sample x from H retain the actual low target U used
to obtain L. Then [x,U] = −. We can take x with its generic labels
to all fourteen columns, and with

    [U,D] = [L,D] for each of the fourteen columns D.

Indeed membership of any fixed ordinary set in L is tested by
membership in the varying target at generic x, by the definition of
a [conditional companion](hit.md). There are only finitely many
conditions here.

Take x as part of a coupled sample x < w on the H,W side of the given
return. Require w to have its generic row on the same fourteen
columns. These requirements are compatible since each restricts
only one marginal to a large set. Append U at index 14.
**No comparison from w to U is prescribed.**

Take two ordinary witnesses.

* The blue pair x,w has a witness receiving − from each. Test its
  triangles with x on all fifteen columns, and those with w on just
  the first fourteen.
* Since [x,L] = +, choose an ordinary l from L receiving + from x
  and with its generic row on all fifteen columns. The resulting
  red edge has a witness receiving − from x and + from l. Test
  both triangles on every column.

The finite test denies the two displayed marks together and gives
a contradiction. In addition to the specified conditions it uses
the usual [sampling and return rules](../alignment/crossing.md).
It needs only the two blue sides at H,W,Q and makes no assumption
about a conditional choice of Q. Rows 15,16,17 are x and the two
witnesses in order. The first fourteen labels of w use row 2 and
the labels of l use row 3.

Run `python3 -B parallel_target.py` with the standard library and
assertions enabled. The [checker](parallel_target.py) verifies the
[certificate](parallel_target.json) by unit propagation. The counts
give generated clauses, retained clauses and intermediate deductions.

    37626 239 144
