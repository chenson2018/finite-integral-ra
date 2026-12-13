# At most six connected components across the ends

In the [finite incidence table](reciprocity.md) join a high probe
and a low probe if their mixed comparison is red. There are **at
most six connected components**. The same bound holds on identifying
vertices with identical neighbourhoods. No sign condition is needed.

## A pair or a square in each component

If the component contains a pair with both joint signs, called
[ambiguous](blocks.md), choose that pair. Otherwise use the finite
subdivision by signs in the same proof. On this component we have
a finite bipartite graph with each edge oriented from its positive
to its negative end. Thus if the arrow is from X to Y the ordered
labels are [X,Y] = + and [Y,X] = −. All choices of probes in the
two classes have these labels.

Every vertex has both an incoming and an outgoing edge. Indeed at
a probe in its class choose conditional companions of both signs
at the opposite end, using the [extreme targets](../../Returns.lean).
Their marginals are partners by [reciprocity](reciprocity.md), with
the stated joint signs. The signs are unique in this component.

Take a shortest directed cycle. It has no chord, since a directed
chord in either orientation shortens it. Choose a probe at each
vertex. Their cycle still has no chord. The [six-cycle exclusion](hexfinish.md) and the
[long cycle exclusions](../parallel/cycles/README.md) leave a
directed square. By the square test in the latter reference,
the two high vertices have identical neighbourhoods and so do the
two low vertices. Thus the vertices on either side miss one another
by [independence for comparable neighbourhoods](blocks.md).

## Fixing a separator

Choose a separator S for the ambiguous pair or for one edge of
the square. A separator is a free probe marked < by the high end
and > by the low end. In the square case **both high vertices mark
S with < and both low vertices with >**.

Indeed the second high vertex cannot have mark >, since it misses
the first high vertex. If it has a red mark d, the low vertex it
hits with sign d has mark < by the [return-sign rule](../alignment/README.md).
This is impossible since that low vertex misses the original low
endpoint, whose mark is >. This includes the case of the original
low endpoint itself. The other low mark follows dually.

Fix these separators simultaneously, one per component.

## Choosing representatives without simultaneous red marks

For each component choose an edge whose two marks at every other
component's separator are never both red. For an ambiguous pair
this already holds, since both signs are possible jointly and the
separator can be sampled last.

For a directed square suppose [S,S] = <, exchanging ends if needed.
The diagonal is blue by the ordered triangle with three samples
from S. Fix one low vertex L. Then [S,L] is red, since a blue
label would be >, and [L,S] = >. Choose the high vertex H for
which [L,H] = [S,L].

Take any other component's separator T. No high vertex of this
square can mark T with <, since it would hit the low endpoint at
T by the blue triangle rule. Dually no low vertex can mark T with >.
Suppose H and L both mark T red. Then [L,T] = −[L,H] by cyclicity.
The other high vertex must mark T with >. A red mark would force
the same sign from L to this vertex as to H. Likewise the other
low vertex must mark T with <.

These last two vertices force [S,T] red. Indeed one has marks
<, > at S,T and the other >, <. Taking S and then T after each
rules out both blue directions. Now the red triangle S,L,T
gives [S,L] = [L,T] = −[L,H], a contradiction. Thus the chosen
edge works at all the other separators, without any change to S.

## The bound

If there were seven such components, take the seven chosen pairs and
their separators. They satisfy all the hypotheses used in the
[seven-pair test](../parallel/six.md). In detail, cross comparisons
between pairs on opposite ends are blue. At a foreign separator a
high mark cannot be < and a low mark cannot be >. We have just
excluded two red marks. The remaining blue marks force hits on
the corresponding endpoints as in that test, so the same sorting
of the records applies. The remaining conditions are ordered
triangles and end restrictions. Hence the existing
[checker](../parallel/six.py) excludes these seven components.
