# Opposite conditional companions missed by their parent

Take a high probe H. A conditional low companion in sign s first
draws an ordinary h from H and then draws from a low probe receiving
sign s from h. Such a probe exists at every h. Write [X,Y] for
an ordered comparison with X sampled first. A hit is a red value.

**For some sign s, every conditional low companion of H in sign s
has at least one ordered hit with H.** This is unconditional in a
nonempty representation. Either end can be called high.

## The two misses test

Take conditional low companions L,N at H in signs +,− respectively,
with mixed return middles W,V in that order. Suppose H misses both
L and N. Then [H,W] = − and [H,V] = + by the
[conditional return rule](silent.md). The four further comparisons
must occupy one of these rows.

| [L,H] | [N,H] | [L,W] | [N,V] |
|---|---|---|---|
| − | + | > | > |
| − | < | > | − |
| < | + | + | > |

We use the [ordered triangle theorem](../ordered_triangle.md)
at each end and a finite test described below. The table excludes
two misses in the reverse direction, which proves the assertion.
Indeed otherwise a violating companion in each sign would give
precisely those four misses.

## Ordinary tails for a silent parent

Suppose H misses every low probe when H is sampled first.
There is one sign s such that **all** conditional companions L in
that sign satisfy [L,H] = −s. Furthermore every return on such a
conditional comparison gives [L,W] = >. Both statements follow
from the table and the independence of the two choices.

For this sign s and a generic x from H, every low target Q receiving
s from x satisfies [Q,H] = −s. Otherwise choose a violating target
for generic x and sample it after x. Its low marginal is a conditional
companion violating the conclusion, since comparisons to H use
fixed ordinary sets.

In particular, for each such x, every sufficiently low y in the
signed neighbourhood [x,y] = s has [y,H] = −s. Here sufficiently
low means below some threshold on that blue chain. If there were
counterexamples below every threshold, a low probe on those
counterexamples would contradict the result for x, by
[signedThreshold](../../TailIteration.lean).

## Verification

Run `python3 -B missed.py` with python-sat or add `--stdlib` for
standard Python only. Keep assertions enabled. The three counts are
generated clauses, retained clauses and intermediate deductions.

    633516 8904 6957

The [checker](missed.py) puts H,L,W,N,V at 0 through 4. Indices
5,6,7 and 8,9,10 carry the high and low ordered triangles respectively,
without prescribed signs. Impose both misses and deny each displayed
row. Apply the [sampling rules](../alignment/crossing.md) and use
the overlap rule on probe rows.

For the entries of `opts`, take parents in the order 1,3,5,6,7,8,9,10.
Option 2i takes a positive conditional companion of the parent
numbered i and 2i+1 a negative one. Start at i = 0 and take every
companion at the end opposite its parent. Append each companion
and its middle in the indicated order. Number the two original
returns 0,1, then the new returns in order of construction.
Entry 8k+4a+2b+c of `witnesses` takes a coupled blue side of return k,
using its high endpoint if a = 0 and its low endpoint if a = 1.
Sample this endpoint and middle with their generic comparisons
to all fixed columns. An ordinary witness receives signs b,c from
the endpoint and middle respectively, with 0 for + and 1 for −.
Use the triangles to each column and the first-sample restrictions
for that witness.

The [untrusted certificate](missed.json.gz) supplies clause indices
and deductions checked by unit propagation under their negations,
followed by a final conflict.
