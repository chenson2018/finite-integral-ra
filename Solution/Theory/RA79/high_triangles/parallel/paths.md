# Paths and neighbourhood inclusion in the crossing graph

Use the [incidence table](../rectangle/reciprocity.md) on high and
low probes. Join two probes on opposite sides when their ordered
comparisons are red. A directed step from one to the other means
the ordered label is + in that direction and − in reverse. Say an
edge is parallel if both labels are the same. A chord of a path
or cycle is an edge of this bipartite graph between nonconsecutive
vertices. No condition on ordered labels between probes on the
same side is implicit.

* **Every chordless cycle of length at least eight is directed**
  in one of its two orientations.
* On either side, inclusion of distinct neighbourhoods has **height
  at most two**. If A is properly contained in both B and C, with
  B and C distinct, then B and C intersect exactly in A.
* **If there is no chordless six-cycle**, then the graph obtained by
  identifying equal neighbourhoods on each side has maximum degree
  at most three. This last implication is local to each connected
  component.

For the first two claims a named neighbourhood is the set of
neighbours of one probe. All neighbourhoods are nonempty by
[pairing](../rectangle/paired.md). Identifying equal neighbourhoods
preserves the inclusion relation and an induced path or cycle in
the reduced graph lifts to one on representatives.

## Paths and cycles

Use vertices numbered from zero along the indicated path or cycle.
Reverse blue if needed so vertex zero is high.

* Test 7 excludes a parallel edge between vertices 1 and 2 on a
  chordless path of seven vertices. Reverse red to make both
  comparisons +.
* Test 8 excludes two directed steps into vertex 1 from 0 and 2
  on a chordless cycle of eight vertices.
* Test 9 excludes two directed steps into vertex 4 from 3 and 5
  on a chordless path of nine vertices.

Any seven consecutive vertices of a chordless cycle of length at
least eight give such a path. Applying test 7 in all positions
shows that each edge is directed. A change of direction would give
two steps into a vertex, up to red reversal. For the eight-cycle use
test 8. Otherwise nine consecutive vertices centred there give the
path of test 9. This proves the first assertion. The
[directed cycle tests](cycles/README.md) apply as a consequence.

The test named `domino` excludes the three rows 110, 111, 011
without additional assumptions. The [component argument](forest.md)
uses this to separate the squares of the reduced graph.

## Inclusion

The remaining tests use submatrices. Rows correspond to high probes,
columns to low probes, and a one indicates a crossing. Either side
may be named high. A question mark imposes no condition.

Test `height` excludes

    100
    110
    111

when the full neighbourhood of the first row is contained in each
of the other two. Indeed this pattern would occur if A were properly
contained in both B and C, with a point of their intersection outside
A and with B and C distinct. Take one point of A, one of that extra
intersection, and one of the symmetric difference of B and C.
Interchange B and C to put the last point in C. In particular a
strict chain of three neighbourhoods is impossible.

## Pairwise incomparable neighbours

Suppose one probe has three neighbours with pairwise incomparable
neighbourhoods A,B,C. Take these neighbours as columns. The original
probe gives row 111. For each ordered pair of distinct indices i,j
there must be a row with one at i and zero at j. Such a row is
either the singleton at i or the complement of the singleton at j.

The following tests give three obstructions.

    spider    double    both
     111       111      111
     100       011      100
     010       101      101
     001       110      011

The last two are excluded unconditionally. The first forces a
chordless six-cycle. Indeed the test excludes it under the
additional assumption that no low probe misses the first row and
hits two of the last three. Such a probe together with the two
rows it hits, the two columns of their ones and the first row
would induce exactly a six-cycle.

If all singletons or all their complements occur, use the first or
second test. Otherwise a missing singleton and a missing complement
must have the same index by incomparability. Both kinds of row
then occur at each other index. This gives the third test after
permutation. Thus in a component without a chordless six-cycle the
neighbourhoods of neighbours of any fixed vertex have inclusion
width at most two.

## Degree bound

In that component suppose four distinct neighbourhoods share a
vertex. Their inclusion order has height and width at most two.
Exactly two are minimal and two maximal, with no element both.
Indeed each of the two sets has size at most two and together
they cover all four. Name the minima P,Q and maxima A,B. There is
a matching of inclusions P ⊂ A and Q ⊂ B after relabelling, since
no element is isolated. Both additional inclusions cannot hold
together since the intersection of A and B would then equal each
of P and Q.

The two remaining tests have rows P,Q,A,B in that order.

    pair      fork
    1100?     1100
    101?0     1010
    1101?     1101
    101?1     1110

* With no additional inclusion, choose the common column, a
  point of P outside B, a point of Q outside A, one of A outside P
  and one of B outside Q. This gives `pair`. The last two columns
  may denote the same probe. The checker never requires distinctness.
* Otherwise name the additional inclusion P ⊂ B. Here A and B
  intersect in P. Choose the common column, a point of P outside Q,
  a point of Q outside A and one of A outside P. This gives `fork`.

The tests exclude the displayed matrices together with their
respective full inclusions, proving the bound.

## Finite verification

Run `python3 -B paths.py` with standard Python in this directory.
The [checker](paths.py) uses the [sampling tests](turns.md)
without overlap. For matrix tests number the row probes first
and then the column probes. Normalize the first row's sign to the
first column to + by reversing red.

For each specified edge in lexicographic order on pairs of indices
put in a separator, marked < at the high probe and > at the low.
Sampling it after both endpoints gives a mixed return. The zero
in the sign field tests only the coupled blue sides. At each
initial vertex append conditional companions in signs + then −
on the opposite side, each immediately followed by its mixed
return middle. Enforce reciprocity throughout and require every
conditional pair to be red in both orders by the
[joint edge equivalence](../rectangle/reciprocity.md). If the
ordered sign from a parent to a companion disagrees with its
conditional sign, both joint signs occur, giving separation on
its return by the [local return theorem](local.md).

Each witness entry (i,j,a,b) uses a blue pair, either a coupled
side at an initial separator or a specified missing crossing.
Sample with generic rows on all probes and take an ordinary
witness receiving signs a,b from the indicated points. The
checker uses a subset of these demands and the generated clauses.
Full inclusions and the additional restriction in `spider` apply
to every low probe among the columns, including newly chosen
companions.

The [certificate](paths.json.gz) is checked by [reverse unit
propagation](../matching/octahedron.py). The four counts after
each test name are witnesses, generated clauses, retained clauses
and verified deductions.

    7 27 1008711 2278 1186
    8 42 1821100 4267 2557
    9 46 2434837 5049 2670
    spider 56 1441539 6974 4145
    pair 38 2459382 4006 1837
    fork 34 1840713 3277 1439
    domino 25 751962 2944 1423
    height 23 678166 2087 433
    double 22 1123816 2601 1067
    both 23 1074450 2799 1380
