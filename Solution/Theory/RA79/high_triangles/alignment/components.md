# Components of reciprocal crossings

Use either blue direction as <. Say X hits Y when the ordered comparison
[X,Y] is red. A reciprocal crossing is a high-low pair with hits in both
orders, of arbitrary signs. A joint red neighbour of X is a high or low
probe that admits a coupling on red edges with X. The couplings for
different pairs may be chosen independently.

**Theorem.** Suppose no reciprocal crossing has a common joint red
neighbour. Then every component with edges in the graph of reciprocal
crossings is complete bipartite. Each of its two parts has no internal
joint red contacts.

Here is the more precise statement. Take high H,T both reciprocal with
a low L. For **every** low U one of the following holds.

1. U is reciprocal with both H and T.
2. H and T both hit U with the same sign. U hits neither.
3. H and T both miss U. If U hits both, its signs to them are equal.

For these alternatives it suffices to assume that no reciprocal
crossing involving H or T has a common joint red neighbour. The
corresponding assertions hold on exchanging high and low.

To deduce the theorem, H and T have the same reciprocal neighbours by
the first alternative and the two exclusions. Along a path, successive
vertices at even positions therefore have the same reciprocal
neighbours. The same holds for the odd positions. This gives complete
bipartiteness. Any two high vertices of a component with edges share
a reciprocal low neighbour, so the assumption rules out a joint red
edge between them. The low vertices satisfy the same conclusion.

There is a restriction on hits between different components too.
Partition each into its high and low parts, treating isolated vertices
as singleton parts. Suppose some member of a part A hits some member
of a part B at the opposite end, in a different component. Then all
members of A hit that member of B with the same sign, by the second
alternative. No member of B can hit any member of A, since that would
likewise make every member of B hit it, giving a reciprocal pair.
By the third alternative all hits from A to B have the same sign,
even when the target varies. This argument permits members of B
which receive no hits from A.

## Verification

Use the [sampling rules](README.md). Run `python3 -B components.py`
in this directory with the standard library. The output gives the
number of clauses, those selected and the extra clauses checked by
reverse unit propagation using [aligned.py](aligned.py).

    157913 387 267

Take H,L,T,U as 0,1,2,3. Reverse red if necessary so [H,L] = +1.
Require both reciprocal crossings. Use the ordered pairs H,L and
T,L to obtain joint contacts with a return for each, with middle
probes 4 and 5. Options 2i and 2i+1 at original probe i take opposite-end
conditional companions of sign +1 and −1 respectively, read from i.
Options 8+2u and 9+2u likewise take companions of the new probe of
option u below 8. Each choice has its own return.

Use ordered triangles, joint edges with a third sample before or
after them, and the mixed return rule for ordered and conditional
targets. Probe indices can repeat with independent samples. The list
`D` contains only end probes. For h equal to H or T and l low,
a common joint red neighbour k in this list forces [h,l] or [l,h]
blue. The helper `contacts` uses the sufficient conditions for
a joint red contact given by a parent-child coupling or a hit in
either order. In the former case no extra literal is needed. Otherwise
a clause for each possible order includes the literal for its blue
comparison. The clauses apply this test to both h,k and l,k.

Finally forbid the three alternatives on the four entries [H,U],
[U,H], [T,U], [U,T]. The checker selects clauses by untrusted indices
and verifies each additional clause by a conflict under its negation.
The final conflict proves the alternatives.
