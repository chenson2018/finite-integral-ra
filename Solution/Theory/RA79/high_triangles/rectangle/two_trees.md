# Two components larger than an edge

Use the [reduced crossing graph](blocks.md). Suppose it has at least
two connected components larger than a single edge. Then the entire
graph has one of the following three forms, up to exchanging ends.

* Two paths on five vertices, one with both leaves high and the other
  with both leaves low.
* These two paths and a single extra edge.
* Two paths on six vertices.

These are necessary conditions. No existence is asserted.

## Choosing the paths

By the [forest theorem](../parallel/nosquare.md) and the
[long path exclusions](../parallel/lengths.md), a component larger
than an edge has a longest path on five to eight vertices. Its two
ends are leaves and the vertices next to them have degree two.
Extra leaves may occur off the path only when it has seven or
eight vertices, by the [shape theorem](../parallel/forest.md).

In two such components choose longest paths with vertex counts n ≥ m.
Number the paths from 0 to n−1 and n to n+m−1. Start the first high,
exchanging ends if needed. If either count is even both starts may be
taken high, since a path of even order may be reversed to start at
either end. For odd n and m take both possibilities for the second
start, indicating a low start with `d` after the counts.

The tests numbered by the two counts exclude all cases except
`55d` and `66`. In `661` append an edge from one additional component,
and in `55d2` append one edge from each of two additional components.
Select a first edge of a longest path in each such component. These
tests give conflicts too. Thus a pair of six-vertex paths exhausts
the graph. No third component larger than an edge can accompany
the two five-vertex paths since its pairing with either path would
force five vertices with leaves on the opposite side. This proves
the list.

## Facts at a leaf

For each path take its first four vertices i,j,k,l from either end.

* The first and third classes miss one another by
  [independence for comparable neighbourhoods](blocks.md). Probes
  in a common class likewise miss one another.
* The [leaf sign rule](leaves.md) gives opposite constant signs
  from class k to j and to l, with the corresponding reverse signs.
  Reverse red to make [2,1] positive on the first path.
* Every separator for an edge of classes i,j separates both entire
  classes. This also holds for **any** middle of a mixed return on
  these classes. Indeed take a high leaf, reversing blue if needed.
  For a joint return h < w < y with h from the leaf and y from its
  neighbour, a leaf probe X cannot mark the marginal W of w with >.
  Sampling X before the joint side h < w rules this out since X misses
  the probe of h. A red mark would give a conditional low companion
  marked < by the [sign rule](repeated.md#signs-at-a-middle). This
  companion is in the class of y, so sampling it before w < y gives
  a blue cycle. Thus every leaf probe marks W with <. On the low
  side mark < is impossible for the same reason. A red mark would
  give a conditional high companion marked >, forcing a hit on
  the leaf despite its neighbourhood containing the leaf's.
  Therefore every probe of the neighbouring class marks W with >.

## A choice on each end edge

Except in test `65`, select two probes in each of the first two
classes at each end, and likewise on each appended edge. In each
such pair of classes choose the probes i,a on the first side
and j,b on the second so that these four signs occur jointly,
each comparison with its own coupling.

    i to j   +       a to j   −
    i to b   −       a to b   +

This is precisely the [end-edge selection](../parallel/forest.md#counting-the-leaves-at-the-ends-of-these-paths).
For a directed square choose its appropriate cyclic order. For an
ambiguous pair repeat each probe on its side. One separator for
the first pair separates all four by the preceding observation,
or by [complete separation](complete.md) for a single-edge component.

No ordinary point can hit members of both sides of these four.
The two hits would have opposite red signs, so a red mark at
their separator is impossible by the return-sign rule. A mark <
forces hits on both low probes. But a high probe hit by the point
has both joint signs to the two low probes, contradicting cyclicity
by sampling the point first. A mark > is excluded dually. This rule
is used for the appended edges.

## Verification

Run `python3 -B two_trees.py` here with standard Python.
The [checker](two_trees.py) uses the
[sampling tests](../parallel/turns.md) without overlap. The first
columns represent the path vertices, followed by appended pairs
if present, high then low. Add the extra probes of the selected
squares starting from each end of the first path, then of the
second path, then on the appended edges.

Take separators for all the path edges in order and then the
appended edges, with the prescribed blue marks. Use the two joint
blue sides of each return, with zero omitting the separate red
comparison. The four signed contacts on each selected square are
tested with any row sampled first or any column sampled last.
Impose the crossing graph on all opposite-end probes and the
leaf restrictions above.

In test `65` replace the square choices by conditional companions
of both signs at each of the four leaves. Append each companion
after the original separators and follow it immediately by its
own mixed return middle. Each companion lies in the neighbour
class of the leaf by [reciprocity](reciprocity.md). Use the signed
joint comparison and the marks just proved.

Ordinary witnesses receive pairs of red signs on the blue sides
of the initial separators. Tests `55`, `65` and `55d2` also use
such witnesses on missing crossings between initial vertices.
For each witness separately take the ordinary endpoints with
their generic rows on all columns. The [certificate](two_trees.json.gz)
selects the witnesses and clauses to use and supplies deductions
checked by [unit propagation](../matching/octahedron.py). The
columns count selected witnesses, generated clauses, retained
clauses and deductions.

    55 53 481105 4067 3721
    65 39 861799 3497 2545
    75 42 578629 5432 5644
    75d 35 522085 4711 4998
    76 46 711046 6729 8038
    77 56 924009 7366 8369
    77d 51 872451 9901 12120
    85 52 766020 7965 9469
    86 53 893075 8710 10163
    87 56 1056186 9283 10355
    88 57 1212409 11392 15801
    55d2 65 1158191 6970 6448
    661 46 879299 7628 8863
