# Bipartite joint neighbourhoods across the two ends

Fix a low probe L in a nonempty representation of 79₈₃. Form the graph
J(L) on high probes admitting a joint red contact to L. Put an edge
between probes admitting a joint red contact to each other. A directed
edge X → Y means a positive joint red contact from X to Y. Both
directions may initially be available. Each edge uses its own coupling.
An *ordered contact* between X and Y means that at least one of the
ordered samples [X,Y], [Y,X] is red. Every ordered contact gives an
edge.

**Theorem.** J(L) is bipartite. In fact there are a finite high test
and a set U belonging to L such that the high points passing the test
with a red neighbour in U admit an ordinary proper two-colouring.
If X → Y → Z in J(L), then X and Z
have identical neighbourhoods there, and every edge incident to either
of them gives an ordered contact. All conclusions also apply with high
and low interchanged.

## Finite test

Take four vertices 0,1,2,3 of J(L), allowing repetitions, with
0 → 1 → 2 and an edge between 2 and 3. The test proves that some
nonconsecutive pair has an ordered contact.

Run `python3 -B paths.py` in this directory with the standard library.
The sampling rules and conflict verifier are as in the
[common-partner test](common.md). Give L index 4 and take mixed
returns from each i in 0 through 3 to L, with respective middles
5 through 8. The first four Boolean variables encode the signs of
these mixed contacts. Variable 5 encodes the sign from 2 to 3.
A true value selects the positive sign. In `joint` the extra guard
literal disables a clause when the opposite sign has been selected.
Ordered label variables start at 6. Both orders of every
nonconsecutive high pair are required to be blue, hence +2.

Options 2i and 2i+1 for i from 0 through 4 take the positive and
negative conditional companions of i at the opposite end, respectively.
Options 10+2u and 11+2u likewise take companions of the probe added
by option u below 10. Each has a mixed return. Options 30+4i and
31+4i use an ordinary common red target of the first blue side of
the original return from i to L, of sign positive and negative
respectively. The next two options use the second side of that return.

The output gives the counts of original clauses, selected clauses
and additional clauses checked by unit propagation.

    336290 3679 1841

## Deductions

By the [common-partner theorem](common.md), J(L) has no triangles.
It has no loops either, since the same probe could then occupy all
three high positions in that test.

Suppose X → Y → Z and let T be any neighbour of Z, possibly Y.
There are no edges XZ or YT, by triangle-freeness and absence of
loops. The finite test on X,Y,Z,T therefore forces an ordered contact
between X and T. Reverse red and interchange X and Z to obtain the
converse inclusion with ordered contacts as well. This proves the
neighbourhood assertion.

Consider any component containing X → Y → Z, where X and Z may
coincide. Write A for the neighbours of Y. They all have the same
neighbourhood B, since any incoming and outgoing neighbours have
the same neighbourhood by the assertion just proved. Every edge
from A to B gives an ordered contact. Also every T in B has
neighbourhood A. Indeed, if T has both an incoming and an outgoing
neighbour, apply the same reasoning with T in place of Y. All its
neighbours have the same neighbourhood as X, hence are adjacent to
Y. Otherwise T is a source or a sink. Use the directed path
T → X → Y or Y → Z → T to give T and Y identical neighbourhoods.
Thus this component is complete bipartite. In each remaining
component with edges every vertex is exclusively a source or
exclusively a sink, which gives a two-colouring there too.

## A uniform ordinary two-colouring

Use the compact space of ultrafilters on ordinary points, with
clopen sets given by membership of a fixed ordinary set. Being a
high probe is closed, as is having a joint contact at a given sign.
Indeed, a contact exists exactly when every pair of sets in the two
probes contains a pair of points with that sign, by ultrafilter
extension. Hence the vertices and directed edges of J(L) are compact.
The subspace D of vertices incident to an edge is compact as well,
by projection.

Each complete bipartite component described above has compact parts
A and B since each is the neighbourhood of a fixed vertex. The
component is also open relative to D. Otherwise there is a limit of
outside edges with one endpoint in the component. Both endpoints
of the limit edge lie in the component, by closedness of adjacency.
They admit an ordered contact, say [P,Q] red. But every vertex
sufficiently close to P also hits the **fixed** Q, by the clopen test
of membership of its red support. This contradicts approximation by
outside edges.

There are only finitely many components containing a directed path
of two steps. The set of possible middle vertices of such paths is
compact by projection, and the relatively open components give a
disjoint cover of this set. On the compact remainder of D the
sources and sinks are disjoint closed sets, since having an incoming
or outgoing edge is closed. The two-colouring of D constructed above
therefore has compact colour classes.

Separate these two colour classes by a clopen set of the ultrafilter
space, possible by compactness and the clopen basis. The corresponding
ordinary set and its complement give two colours to all points.
If the ordinary conclusion failed for this colouring, for every
finite high test and every U belonging to L there would be a
monochromatic red edge passing the test with both endpoints having
red neighbours in U. Take an ultrafilter limit of such quadruples
as the test increases and U shrinks through L. Both neighbour
marginals equal L, so the two endpoint marginals give an edge of
J(L) with the same colour at both ends, a contradiction.
