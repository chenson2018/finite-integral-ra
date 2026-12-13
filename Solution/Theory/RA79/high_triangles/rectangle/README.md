# A red rectangle at the two ends

The [constant sign theorem](uniform.md) strengthens this result on
all bases. The [opposite ordered signs theorem](opposite.md) also
provides a common middle with a constant sign on a countable base.

In a nonempty representation there are a high probe P, a low probe Q
and sets A in P and B in Q such that **every pair in A × B is red**.
In particular the sets meet every high and low test respectively.
This holds with no countability assumption.

We prove a stronger alternative. Say that W separates P,Q if the
ordered comparisons give [P,W] = < and [Q,W] = >, always taking P
high and Q low. A pair is reciprocal if both [P,Q] and [Q,P] are red.

* Some W separates some P,Q.
* In the absence of such W, **every** reciprocal pair has a rectangle
  of constant red sign on sets belonging to those very probes.

In the first case choose A,B on which the marks to W are as stipulated,
restricting both to the extreme regions of the finite uncovered test.
For x in A and y in B, a sample from W gives x < w < y. Hence y < x
is impossible. A point of the test blue to both x,y lies above y and
below x, so x < y is impossible too. The points are distinct by the
same test. This is [redRectangle](../../UniformRed.lean).
The second case gives the assertion since
[a reciprocal pair exists](../reciprocal.md).

## Proof of the alternative

Assume that no W separates any opposite-end probes. Let H,L be any
reciprocal pair. The [equal-sign argument](../parallel/README.md)
excludes equal signs, since then a return middle separates H,L.
Use + and − for the two signs. Reverse red to make [H,L] positive,
so [L,H] is negative.

Suppose there is no uniformly positive rectangle on sets in H,L.
There is a nonprincipal probe Z with separate joint contacts

    H → Z → L.

Here arrows indicate positive red. This follows from
[nonuniformPath](../../UniformRed.lean). Indeed one can couple H,L
on pairs whose comparison differs from + by extending the product
filter restricted to such pairs. Equality is impossible by the extreme
tests. Every remaining label permits the indicated two-step witness.
Its marginal cannot concentrate on a point z, as that would allow us
to take the positive ordered pair from H,L with the same two labels
through z, violating cyclicity.

Take a return h < w < l on H,L, with middle W. At H the mark [H,W]
cannot be > by the high diagonal miss. It cannot be + because L would
have to be below W by the return-sign rule and hence hit itself.
Dually L cannot have mark < or −. At least one of the marks is red
by our assumption. We can arrange [H,W] = −, exchanging the ends
and reversing both blue and red if necessary. This exchange preserves
the stated conditions on the joint contacts with Z.

Take the [ordered high triangle](../ordered_triangle.md). The two
finite tests below exclude each of its possible orientations. This
contradiction proves the second alternative.

## The two tests

Run `python3 -B check.py` here with the Python standard library.
The script regenerates the formulas, restricts to selected clauses
and [checks](../matching/octahedron.py) the extra clauses by reverse
unit propagation, then checks a final conflict. Both the selection
and the additional clauses in the compressed file are untrusted.
The counts are generated, retained and checked clauses respectively.

    positive 2893127 6776 4669
    negative 2893127 6444 4637

Number H,L,W as 0,1,2, the ordered triangle as 3,4,5, and Z as 6.
For each end probe add both conditional companions on the opposite
end, using L as the positive companion of H and H as the negative
companion of L. Use a single return on H,L. The mark rule applies to
both ordered comparisons, regardless of the joint sampling chosen
for that return. Repeat the expansion at the new end probes. There
are 55 columns. Z carries no assumption about ends or bounds.

The formula uses the [sampling and return rules](../alignment/README.md)
and [overlap rule](../../CrossOverlap.lean). The first 23 columns,
before the second expansion, also receive the ordinary witness tests
from the [three-colour argument](../nopath/README.md). Each joint blue
side requires two common signed neighbours. For opposite signs use the
ordered comparison with the middle sampled first, requiring a witness
only when the comparison allows those signs. These extra ordinary rows
receive all column constraints on those first 23 probes. No comparison
between two ordinary rows is required. The last loop excludes the
stipulated separating marks at any of the columns.
