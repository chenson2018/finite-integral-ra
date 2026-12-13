# Simultaneous low chains

In any nonempty representation there are a single finite test F and **at most
fifteen fixed low blue chains** such that every high point passing F
is red to every member of at least one of the chains. Each chain
meets every low test. Exchange the ends for the dual conclusion.

By [pairing](paired.md) and [separation](../parallel/separated.md)
every high probe has a separated low partner. By [fifteen partners](../alignment/fifteen.md)
there are low probes Tᵢ such that each high probe has a red rectangle
with some Tᵢ. The sets on the low side might initially depend on
the high probe.

For each rectangle choose its high and low sets. The high sets cover
the space of high probes, where a set covers a probe when it belongs
to that probe. Some finite subfamily covers an entire high region.
Otherwise the complements together with the high tests have the
finite intersection property and extend to a high probe missed
by every high set. Now intersect the finitely many chosen low sets
for each index. This keeps membership in Tᵢ. Each Tᵢ has an incoming
hit, so one can restrict further to a set in Tᵢ lying in a signed
red neighbourhood, which is a blue chain.

[ActiveRectangles.lean](../../ActiveRectangles.lean) proves
the simultaneous selection in `uniformRectangles` and the
reduction in `endRectangles`. The four-pair test, pairing and
separation use external certificates.

## Keeping the bounded middle chains

For each separated pair H,L with separator W, choose sets A in H,
B in L, C in W by [commonMiddles](../../CommonMiddles.lean).
These are blue chains with all edges red across A and B. The
chain C has ordinary lower and upper bounds. Given any finite
subsets of A and B, infinitely many members of C lie above all
the selected members of A and below all the selected members of B.

Apply the finite subcover argument above to the sets A and then
to the sets B. Take the union of the two finite lists of triples
and the union of the two finite tests. Thus the A sets cover
a high region and the B sets cover a low region, with all the
middle properties retained. See [middleCover](../../MiddleCover.lean).
The size bound of fifteen used intersections on one side and does
not carry over to this conclusion. This covers the two sets of
endpoints. A red edge between the regions could still have its
endpoints in different triples.
