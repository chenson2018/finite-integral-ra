# One five-vertex path and isolated edges

The [reduced mixed graph](blocks.md) cannot consist of one path
on five vertices and any number of single-edge components.
The [forest bound](../parallel/forest.md) permits at most four
additional edges. Zero or one is excluded by the
[short path tests](shortpaths.md). This proof handles two,
three and four additional edges.

Write n for two plus the number of additional edges. Number the
high leaf classes Hᵢ and the low classes Lᵢ by 0 through n−1,
exchanging ends as necessary. The path is

    H₀ L₀ C L₁ H₁.

The remaining components each consist of Hᵢ,Lᵢ. The high centre
class C partners L₀ positively and L₁ negatively after reversing
red if necessary. Also L₀ to L₁ is positive, including joint
comparisons. These signs follow from the [leaf lemma](leaves.md).
The matched pairs Hᵢ,Lᵢ are called outer edges. No ordinary point
hits both classes on an outer edge, by the degree-two result
there and the [complete component argument](complete.md).

## Choosing separators

Fix a probe in C, choose one probe in each Lᵢ for i = 0,1 and
let Wᵢ be a separator of the centre probe and that low probe.
At each remaining index choose a separator on its single edge.
Write xᵢ for the mark [x,Wᵢ], whether x is a point or probe.
We use the following consequences of the same two arguments.

* Every Hᵢ has mark < and every Lᵢ has mark > at i. At other
  indices a high leaf cannot have mark < and a low cannot
  have mark > since this would require a missing mixed contact.
* At W₁ all members of H₀ have red marks. Indeed they miss both
  endpoints used to choose W₁, by independence from C and the
  mixed graph. Every member of L₀ has mark < there, as in the
  [leaf proof](leaves.md). The same holds interchanging 0 and 1.
  In particular W₀,W₁ compare by red in each order, since L₀
  and L₁ have the two opposite pairs of blue marks.
* A probe of C has mark < or − at 0. It cannot have mark >
  by independence within C. Mark + is impossible by its
  positive contact with L₀ and the
  [return-sign rule](repeated.md#signs-at-a-middle). At 1 its
  mark is < or +. At further indices it cannot have mark <.
  The chosen centre probe has both marks <.
* At each outer edge there exist representatives with **no
  simultaneous red marks** at any index. Indeed, use the
  [selection of a pair or square](../parallel/forest.md#counting-the-leaves-at-the-ends-of-these-paths)
  in that cell. The [representative proof](components.md) applies
  to these separators. Its requirements are the two own blue
  marks, the exclusion of those respective marks at other indices,
  and the two joint signs on a single pair or the oriented square
  on two vertices of each side. These hold also for indices 0,1
  because the separators already separate both entire classes.

It follows as in [the isolated test](isolated.md) that the two
ordered labels between any two different separators cannot be
equal blue labels. For example, if both were < then a high
representative at the first index could not mark the second
with >. A low representative could not mark the second with <.
Both would have red marks there. Two > labels are excluded
by reversing blue.

## Four additional edges

Run `python3 -B pathfour.py` here with standard Python. The
[checker](pathfour.py) uses the [sampling tests](../parallel/turns.md)
without overlap and replays the [certificate](pathfour.json.gz)
by [unit propagation](../matching/octahedron.py). It prints the
numbers of generated, retained and intermediate clauses.

    2268584 6221 5557

Here the original probe indices are 0 through 4 in **path order**
then four further pairs, high first. At each outer edge use
the [same joint square selection](two_trees.md) as for two
paths, allowing repeated probes. Add the extra high and low
vertices of each square in order, beginning with the left and
right outer edges of the path. Impose both mixed orders, the
signs above, independence within each class and independence of
each path leaf from C.

Append a separator for each of the four path edges from left
to right, then for each isolated edge. All separate every
selected probe of the endpoint classes since C has only one
representative. The middle two path separators are W₀,W₁ above.
Use their additional marks on the outer classes and prohibit
simultaneous hits of the two classes on any outer edge for
every row.

As in the two-path test, take ordinary witnesses receiving
all four pairs of signs on each coupled blue side at a
separator and on every missing mixed edge among the original
probes. For the latter comparisons sample one probe then the
other. The tests use generic labels of the samples to all
columns and sample each column last to check a witness.

## Two and three additional edges

The [second checker](pathmarks.cpp) adapts the
[complete-component calculation](../parallel/large.md).
Run here with GNU C++17 and libstdc++.

    for n in 4 5
    do
        g++ -std=c++17 -O3 -march=native -DORD="$n" pathmarks.cpp -o /tmp/ra79-pathmarks
        /tmp/ra79-pathmarks
    done

The two outputs are

    2 3 4
    3 114 214
    2096 1784 587 78899 434 559 0

    2 3 4
    3 114 214
    4 2498 9868
    6900 4454 1598 399910 1333 1485 0

A short line gives a restriction size, representatives saved
and distinct labelled matrices saved. The final line gives
the full matrices passing the mark tests, those passing
`assigned`, those passing `mids`, the total and maximum numbers
of profiles generated, and the cases surviving the two rounds
of comparison tests. The last count is zero.

### Matrices and generic marks

Labels 1,2 are +,− and 3,4 are <,>. The end b is 3 for high
and 4 for low. Classes Hᵢ have numbers i, classes Lᵢ numbers
n+i and C number 2n. Each mark row stores the positions of
each label as a bit mask.

Enumerate ordered off-diagonal labels between separators. Impose
the restrictions above and all triangles on distinct indices.
The function `fits` tests each row against two later separators
in either order. For each class take the list of all generic mark
rows consistent with the displayed rules. The function `choose`
requires an outer pair without a common red coordinate.

For a comparison from a row x to a target probe Y of end b
and row y, `tar` checks the triangle with each separator last.
A blue comparison has label b. At a noncentral target it
excludes xᵢ opposite to b because this would force a hit to
every probe in the target class. A red comparison of sign d
requires y to have the mark opposite to b wherever x has
mark d, by the return-sign rule. Also xᵢ cannot be b at a
noncentral target since x would then hit both sides of that
outer edge. At C a hit of sign d prohibits < at the index
where C sends the opposite sign, since a hit on that low
class would violate cyclicity.

The function `act` adds the mixed graph, fixed signs and
independence for comparable classes. For a generic ordinary
sample these class restrictions hold simultaneously for every
target in such classes, by the [finite table](reciprocity.md)
and [independence](blocks.md), using the uniform joint signs
where specified.

Iterate the following tests in `active`.

1. For each row x require some row in each class allowing
   comparisons in both orders, including a centre row with
   both marks < at the first two positions.
2. For a high leaf probe require both signs of joint contact
   to its low class. For a low probe at an isolated edge require
   the same to its high class. For L₀,L₁ require signs +,−
   respectively to the corresponding high leaf. These follow
   by choosing conditional companions and using the fixed
   central signs. In testing a joint sign both rows must pass
   `act` with converse labels. In fact their marks at their
   own index are blue. At any other index the triangle with
   that separator last forces a blue mark at the second probe
   if the first mark agrees with the joint sign. It must be
   opposite to the second probe's end. This also proves the
   reverse check. The rows can still be sampled independently
   for the first test.
3. At an ordinary sample of the probe carrying x, take two
   targets at its own end, one of each sign. Additionally take
   a target in each class at that end forced by an opposite
   blue mark if not already selected. Each target must pass
   `act` in its sign and allow some ordered comparison back to
   the original probe. For any two of these targets test both
   sampling orders after the point. With equal signs both
   comparisons must be blue. With different signs a red label
   between targets must be the sign from the point to the first.

Prefixes always include indices 0,1. A proper restriction uses
only the additional compulsory targets in test 3, since the
signed targets may be outside the restriction. The centre class
is retained. Use the lexicographically first matrix under
permutations of the remaining indices and simultaneous path
reflection and red reversal. The order reads both directions
for pairs i < j in order of increasing j then i. A smaller
canonical prefix would improve the full sequence as well.
Save every passing proper restriction with its relabellings.
The test `known` requires membership for every deletion of
an isolated index. Deleting the last is already guaranteed by
extension from a passing prefix. A key stores all off-diagonal
entries as base-four digits with leading 1.

### Target selections and witnesses

For each ordinary point choose its four target classes in order
high +, high −, low +, low −. On each end the compulsory classes
are the indexed ones where the mark is opposite to that end.
Choose the first available class in numerical order among these,
then among all others. C is in the second group. The tuple
`q` records these choices. The first compulsory class at each
end must be selected in at least one sign. For each choice every
preceding compulsory class must be hit in the opposite sign.
These hits are recorded along with the selected ones in `hits`.
The function `marked` records classes hit on every probe by a
compulsory mark.

The function `add` checks known hits against the outer-edge
prohibitions and the signs in the triangles C,L₀,L₁. For example
a positive hit to C precludes a hit to L₁, and any hit to L₀
must be negative. Simultaneous hits to L₀,L₁ must respectively
be positive and negative. These checks also use compulsory hits
whose signs are unknown.

For any ordinary comparison from x to y, `comparison` tests the
triangles with the marks. A red sign d is also impossible if
x has a known hit in sign d in a class where y hits every probe,
or conversely with reversed signs. This follows by sampling
the hit probe last. The test `reaches` for a target probe
adds `tar` or `act`, the hit check just described, and the
requirement that an additional hit in a sign cannot precede
the class already chosen in that sign.

The remaining tests are as in the
[profile calculation](../parallel/large.md). For clarity,
a generic profile on an end class records the marks and the
four selections of a generic ordinary point of its probe.
To see why the copies in `Arc` suffice, choose disjoint ordinary
regions for the end classes, sufficiently far out for the class
and fixed sign restrictions above to hold against all target
probes. This is possible by the finite table and the uniform
regions for fixed joint signs. Each region belongs to every
probe of its class. Within that region use the generic copy only
if this profile is generic for some probe of the class. Use the
unrestricted copy for all other points. Since profiles form a
finite set, each probe concentrates on one profile, so this
restriction leaves a set in every probe of the class.
Each probe then samples its own generic copies, and every
ordinary point has a copy to use for comparisons and witnesses.

* In `assigned` prune generic profiles requiring compatible
  comparisons in both orders with a profile in each class.
  Each selected pair of opposite signs at an end must be
  attainable by two target profiles with compatible ordered
  comparisons after the point. Apply these tests also when
  generating ordinary profiles, requiring only the forward
  comparisons to the generic lists.
* Each separator has a profile whose marks agree with its matrix
  row and have a blue diagonal. Require some such profile which
  can be reached in the indicated mark from a profile of every
  class. This is `mids`.
* In `Arc`, keep possible ordinary comparisons in `edge` and
  comparisons to generic profiles in `T`. Prune using the
  preceding requirements, retaining a possible target for
  every separator mark. A unique remaining profile of a class
  must be attainable from every row.
* In the second pass each red edge must allow comparisons
  to the four selected targets of its first endpoint. For
  a sign d edge and a sign r target, the second endpoint
  may miss the target or, only if r differs from d, hit it
  by d. Finally each surviving edge requires every legal
  pair of labels to a third point to be witnessed among
  surviving edges. The deletions preserve realized profiles
  and comparisons.
