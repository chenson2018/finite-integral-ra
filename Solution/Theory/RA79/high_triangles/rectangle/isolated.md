# The components consisting of a single reduced edge do not suffice

This is the earlier external calculation. The [Lean proof](../../Nonrepresentation.md#5-closing-the-cases-in-lean)
uses ordered representatives and successive witnesses to exclude
a graph consisting entirely of isolated edges.

Use the [incidence graph](reciprocity.md) with every high and low
probe as a vertex. Call a connected component complete if every high
vertex of that component is adjacent to every low vertex of it. After
identifying equal neighbourhoods such a component is a single edge.
There is no condition here on the red signs, even within one such cell.

**There is an ordinary point, an end and a red sign such that none
of its targets of that sign at that end belong to complete components.**
In particular, some component is incomplete. A target of x in
sign d is a probe P with [x,P] = d. Each sign occurs at each end
by the [extreme neighbour property](../../Returns.lean).

Use the [structure of one complete component](complete.md), including
the generic availability of both signs, the detection of a side by
one mark and the prohibition on an ordinary point hitting both sides.

## The choice of separators

Suppose all four target requirements at every point can be met
within complete components. These components have no induced
six-cycle, so there are at most six of them by the
[component bound](components.md). Index them by i and choose one
separator Sᵢ for each, precisely as in that proof. In particular
each component has representatives Hᵢ,Lᵢ such that for all j distinct
from i at least one of their marks at Sⱼ is blue.

The ordered comparisons of two distinct separators cannot both
be <. Otherwise the high representative of the first component
cannot be marked > at the second separator, by taking the first
separator and then the second. Nor can the low representative be
marked < there, by taking the second separator and then the first.
Both marks would have to be red. The case of two > labels is dual.

## At most three complete components

One component is impossible by the exclusion of hits on both
sides. For two or three, use the [three-component argument](../parallel/three.md)
from the mixed-index step onwards. Its inputs are established
above. In detail, targets of both signs in one side force the blue
mark opposite to that side, since a mark of its own side would
force a hit on the other side and a red mark contradicts the
return-sign rule. A point with these two targets misses every
point having the same mark there, since such a point also hits
the entire side. With two components the resulting two-colouring
is impossible. With three, run the [checker](../parallel/three.py),
which requires at least one red sign between the two generic
profiles in a component. The output is `806 2 0`.

## Four, five and six complete components

Use the [profile calculation](../parallel/large.md) with
`ISOLATED` set to the number of components. The explanation there
applies with the following changes.

* The initial test `choose` requires one pair of mark rows at each
  index without a shared red coordinate. This is exactly the
  representative property just proved. It also holds on any
  restriction to fewer coordinates.
* In `pairwise`, for each generic mark row on one side require
  for **each** red sign d some generic row on the opposite side
  of the same component allowing that sign. The two rows so
  obtained may differ. Indeed at the first probe select the
  conditional companion in sign d, and take its generic row.
  This gives a joint comparison in sign d. At any other index
  where the first mark is d the second mark must be blue, by
  cyclicity with that separator sampled last. It is necessarily
  the blue mark opposite to the second probe's end, since the
  separator belongs to another component. The converse holds
  at a coordinate where the second mark is the opposite sign.
  These are the two tests `target` in the code, including the
  prohibition on equal red marks. The own coordinate always
  passes by its two prescribed blue marks.
* For a fixed pair of generic profiles in one component at
  opposite ends, the functions `valid` and `flag` require at least
  one red direction between ordinary samples. No pair is assumed
  to realize both directions.
* The other rules use the properties proved above. In particular
  a generic sample of any listed end probe has both signs in its
  own component at the opposite end. This is its unique compulsory
  component on that end, so the priority convention for assigning
  target indices still records it twice.

From this directory run the following with Python 3 and GNU C++17.

    python3 -B ../parallel/three.py
    for size in 4 5 6
    do
        g++ -std=c++17 -O3 -march=native -DISOLATED="$size" ../parallel/large.cpp -o /tmp/ra79-isolated
        /tmp/ra79-isolated
    done

The final counters in the [same order](../parallel/large.md)
are as follows. The last zero in each row means that no case
remained unresolved.

    2639 1613 1533 617 102312 597 604 0
    221886 27589 27273 9245 1005540 2022 9170 0
    191521 1526 1505 1110 293420 5050 1110 0
