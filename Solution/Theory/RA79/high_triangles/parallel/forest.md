# Components with no induced cycle longer than a square

Use the reduced bipartite [crossing graph](../rectangle/reciprocity.md),
identifying vertices with identical neighbourhoods. Limit attention
to connected components without an induced cycle of length at least
six. In particular this applies to every tree component.

Write s for the number of single-edge components and t for the number
of other components under consideration. Then

    s + 2t ≤ 6.

The argument gives additional structure. A tree component consists of
a path with some extra leaves. For a longest path of n vertices
numbered from 0, extra leaves may occur only at positions 3 through
n−4, at most one at each, with no consecutive positions. A component
containing squares has a similar description after deleting two
specified vertices per square.

## Shape

By [the inclusion tests](paths.md) the maximum degree is three.
Two squares cannot share an edge. Their union would contain the
forbidden domino unless there were an extra crossing on the six
vertices. In that case two vertices on the same side would have
all three opposite vertices as neighbours, making them identical
after reduction. In degree at most three two squares sharing a
vertex would share an edge. Thus the squares are vertex-disjoint.
Every cycle is a square, since a shortest longer one would have to
have a chord, splitting it into two shorter cycles sharing the chord.

No leaf can be adjacent to a vertex on a square. Otherwise its
one-element neighbourhood is properly contained in those of two
other vertices of the square, whose intersection also contains the
opposite vertex. This contradicts [the intersection rule](paths.md).

At every vertex v of degree three, two of its neighbours have
comparable neighbourhoods, say N(a) properly contained in N(b),
by the width bound in [paths](paths.md). If a is not a leaf, its
other neighbour gives a square on v,a,b and that neighbour. Thus a
vertex of degree three off the squares has a leaf neighbour. There
is at most one, by reduction. On a square this argument forces a
and b to be the two neighbours on the square. They have degrees
two and three respectively, since a cannot be a leaf. Conversely at
least one vertex on each side of every square has degree three,
by reduction. Applying the preceding argument to each such vertex
gives exactly one on each side.

Delete the two degree-two vertices of each square. The two remaining
vertices stay connected by their original edge and now have degree
two. This yields a tree and does not change the leaves. Every vertex
of degree three in the tree has one leaf neighbour. A longest path
contains all its non-leaves. Indeed an internal vertex of the path
with a neighbour off it must have degree three, and its third
neighbour is a leaf unless one of the two path neighbours is a leaf.
In that exception the third neighbour must also be a leaf by
maximality, impossible by reduction. The second vertex from either
end therefore has degree two.

Two leaves cannot have distance three in the original graph.
Suppose A,L,H,B in that order form such a path, with A high and B
low. Choose a separator W of A,L. The mark of B at W cannot be >
because B misses A. It cannot be < because B would hit L, impossible
by [independence for comparable neighbourhoods](../rectangle/blocks.md).
If the mark is red, take a conditional high companion of B in
that sign. It has mark > at W and therefore hits A, again impossible
since this companion belongs to class H and N(A) is contained
in N(H).

A path of length three between leaves after the deletions would
already be such a path in the original graph. This rules out the
four-vertex path component, extra leaves at the third vertex from
either end and extra leaves at consecutive positions. A three-vertex
path is impossible by reduction. Hence outside single-edge components
the longest path has at least five vertices. Its two end leaves have
neighbours of degree two in the original graph as well, since neither
neighbour can be on a square.

## Counting the leaves at the ends of these paths

Select the two end edges of such a longest path in each component
other than a single edge. Also select each single edge. These edges
form an induced matching even before the deletions. Indeed no
deleted vertex is selected and the retained graph is a tree in
each component.

## Choosing representatives directly

Here is a shorter argument for the count, formalized in
[CrossChoice.lean](../../CrossChoice.lean) and
[CrossMatching.lean](../../CrossMatching.lean). Its starting point
is any induced matching of terminal edges. Each edge has a leaf
endpoint and its other endpoint has degree at most two. No
assumption about cycles elsewhere in the graph is needed.

Work on one selected edge, exchanging ends to put its leaf on
the high side. Write A for the high class and B for the low class.
Choose a separator S for any pair from A,B. It separates every
such pair by [the leaf mark argument](../../LeafMarks.lean).
Every high probe in A has joint comparisons of both signs into
B. There is a single sign d such that every low probe in B has
a joint comparison of sign d into A. If B is a leaf, either sign
works. Otherwise let K be its other neighbour. Every neighbour
of A also neighbours K. Take d to be the constant sign from K
into B given by [the leaf sign rule](../rectangle/leaves.md).
A high target of sign d from a probe in B cannot belong to K,
so it must belong to A.

Take a walk H,L,P,Q,D alternating between A and B, every step
a joint comparison of sign d. Only the marginals need agree at a
shared endpoint. From L one may now take two steps of either sign.
For d use P,Q. For the opposite sign go back to H and take a
companion of that sign. From P one may likewise take Q,D or L,H.

Suppose [S,S] = <. Then [S,L] is red since a blue comparison
would put S above L, contradicting the triangle S,L,S. From L
take two steps of this red sign r, to X then Y. Take a step of
the other sign from L to Z. Select X,L as representatives.

At any foreign separator T, no high probe of A marks T with <
and no low probe of B marks T with >, since either would give
a forbidden cross edge. If X and L both mark T red, their marks
are r and −r respectively by sampling T after the joint step L,X.
The step L,Z then prevents a red mark at Z, and X,Y prevents
one at Y. Thus [Z,T] = > and [Y,T] = <. Their opposite blue
marks at S force [S,T] red. But S,L,T now forces [S,L] = [L,T],
a contradiction. When [S,S] = > exchange ends and start at P.

The representatives work simultaneously at all foreign separators.
The [seven-pair exclusion](six.md) in its general form
[`parallelSixCard`](../../ParallelSix.lean) proves the bound.

## Alternative via a finite subdivision

On each selected edge X,Y choose either an ambiguous pair or a
directed square within that cell. Here ambiguity means that both red
signs are possible jointly on a pair of probes with these marginals.
To justify the choice assume the cell has no such pair. It admits
a finite subdivision by constant signs by the
[rectangle decomposition](../rectangle/blocks.md). Discard parts
which carry no end probe. Each probe at either endpoint has
conditional companions of both signs, and these give the stated
signs in their cells by uniqueness.

If the component is a single edge, every part thus has both an
incoming and an outgoing arrow within the cell. Otherwise X is a
leaf and Y has just one other neighbour K. The
[leaf sign rule](../rectangle/leaves.md) makes the sign from Y
to K constant. Thus every part at Y has a contact within X of
the other sign. At X every part has contacts of both signs within
Y. Consequently in the oriented subdivision of this cell either
all indegrees are positive or all outdegrees are positive.
A shortest directed cycle then exists, and must be a square
because this cell is complete bipartite. Its opposite vertices
belong to the same original class.

Now apply the [representative argument](../rectangle/components.md#fixing-a-separator)
to the selected cells. It only needs the two cross pairs of any
two selected cells to be blue, as holds for our induced matching.
It gives one pair per selected cell, separated, with no two red
marks at any other selected separator. The
[seven-pair test](six.md) therefore bounds the number of selected
edges by six, as claimed.
