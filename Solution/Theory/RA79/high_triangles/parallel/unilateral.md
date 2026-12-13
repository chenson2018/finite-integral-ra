# One-way crossings out of an end probe have one sign

Let H be a high probe. For all low probes L with [H,L] red
and [L,H] blue, **the sign of [H,L] is the same**. The ends
are interchangeable.

Consequently, if [H,L] = + and [L,H] is blue, **every negative
conditional low companion Q of H is reciprocal with H**. Indeed
[H,Q] is red by the [missed companion theorem](../rectangle/forced.md).
If it is −, the one-sign result gives the reverse hit. If it is +,
the [mismatch theorem](../rectangle/mismatch.md) gives the reverse
hit. In this latter case [Q,H] must be −, since + would force a hit
from L to H by [separation from targets](../rectangle/parallel_target.md).

## The finite test

Suppose H sends one-way crossings of signs + and − to L and P
respectively. By [pairing](../rectangle/paired.md) choose partners
K of L, N of H and J of P, with separators. Use the following
eleven columns, numbered from zero.

    H   L   K   N   P   J   W   U   V   T   S

Take W and T as middle columns for the ordered crossings from H
to L and P. Take U,V,S as separators for K,L and H,N and J,P
respectively. On each separated pair the separator can be sampled
after the two endpoints to give a joint mixed return. A zero in
the sign field of a return in the code uses its two blue sides
and skips the joint red sign test. The ordered comparisons
between the endpoints are still constrained by their marks.

Use the [sampling rules](turns.md) without overlap. P can serve
as the constant negative conditional target at H. For seven more
opposite-end conditional comparisons, each followed immediately by
the corresponding mixed middle, the parents and signs are

    (1,+) (1,−) (3,+) (3,−) (4,+) (4,−) (5,−).

For each witness entry (i,j,a,b) take ordinary samples on the
indicated joint blue side with their generic rows on the 25 probes.
Take a witness receiving signs a,b from these two points. Check
each resulting edge against every column taken last.

## Ordinary profiles

Project the test on the first ten columns and rows, through T.
This gives ten candidate matrices. For each matrix take all possible
ordinary rows to these ten probes. Use the blue direction required
by each end. Test each row before every ordered comparison and
before each coupled blue side at W,U,V,T. Use the
[return-sign rule](../alignment/README.md) for these four middles.
When a row sends the same red sign to a middle and to an end
probe, that end probe has mark > if high and < if low.

Initially allow every labelled edge between rows compatible with
each column taken last. Iterate the following deletions.

* Keep a row only if it has its prescribed labels to the ten rows
  of the matrix. For each end and each red sign it also needs an
  edge of that sign to a surviving row with all marks required by
  the return-sign rule for a target at that end. This follows by
  taking a target probe in the indicated sign using the
  [signed threshold lemma](../../TailIteration.lean), then taking
  an ordinary sample with its generic row.
* Remove edges to deleted rows. For every remaining edge and every
  legal triangle on it, the two rows must have a witness row with
  the required labels. Delete unsupported edges and their converses.

Every ordered comparison and the eight coupled blue sides must
survive between their prescribed rows, since they can be sampled
with those rows. Each candidate matrix fails this requirement.

## Verification

Run `python3 -B unilateral.py` here with standard Python. The
[checker](unilateral.py) rebuilds the clauses, rules out any matrix
outside the [list](unilateral.json.gz) by
[reverse unit propagation](../matching/octahedron.py), and runs
the profile test on each listed matrix. It prints the clause count,
matrix count, intermediate deductions and number of survivors.

    259902 10 3634 0
