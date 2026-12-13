# Five and six parallel components

Suppose every reciprocal crossing has equal red signs in the two
orders. No list of five or six nontrivial reciprocal components
supplies both signs at both ends to every ordinary point.

Consequently **some ordinary point has a sign and an end for which
every target of that sign at that end has no reciprocal partner**.
There are [at most six](six.md) nontrivial reciprocal components,
and lists of at most four are already excluded by the
[three](three.md) and [four](four.md) component tests. Each ordinary
point has targets of both signs at both ends by the
[signed threshold lemma](../../TailIteration.lean).

In particular, **if every high and low region needs at least five
colours, there is a reciprocal crossing with opposite signs**. For
then every end probe belongs to a separated pair by the
[two-sign argument](../rectangle/silent.md). Such a pair is
reciprocal. In either sampling order a blue comparison would
place the low sample below the high sample, impossible with
the separating middle sampled last.

Use GNU C++17 with the libstdc++ bit set iteration functions.
The two runs took about one and five minutes, respectively, on
one CPU core here.

    g++ -std=c++17 -O3 -march=native large.cpp -o /tmp/ra79-five
    /tmp/ra79-five
    g++ -std=c++17 -O3 -march=native -DSIX large.cpp -o /tmp/ra79-six
    /tmp/ra79-six

## Setup

Suppose such a list of n components exists. Use
[the same assignment](four.md) of four targets to each ordinary
point, lying in components from the list, and the same returns
Wᵢ. The tie-breaking rule below refines this assignment. We
need only the tuple q of their four indices, in the order high 1,
high 2, low 1, low 2. As before the two high indices are disjoint
from the two low ones.

Use red labels 1,2 and blue labels 3,4 for <,> respectively.
Write b = 3 for high and b = 4 for low. A bar denotes reversal,
implemented by `flip`. An end class consists of the probes on one
side of one component. Its index in the program is i + n(b−3)
for component i and end b. The mark row of an ordinary point or
a probe X is xᵢ = [X,Wᵢ]. For a probe in class (i,b) the mark b
occurs exactly at i. The auxiliary array `R.q` in a mark row stores
bit masks for the positions of each label. `Prof.q` in a full
profile is the four-tuple of target indices.

## Middle matrices and mark rows

As in [four.md](four.md), use only off-diagonal entries
wᵢⱼ = [Wᵢ,Wⱼ]. The enumeration tests the six ordered triangles for
each triple and prohibits identical blue labels in both orders.
For every i the test `choose` requires a high and a low mark row
in component i. They have their respective own marks at i. At
every other coordinate they cannot both have red marks, by taking
that middle last after the two reciprocal sampling orders. The
test `fits` takes the sample with a given mark row before two
different middles.

Lexicographically minimize the sequence of pairs (wᵢⱼ,wⱼᵢ) for
i < j in order of increasing j, then increasing i. Allow arbitrary
permutation of components and independent red and blue reversal.
It suffices to extend canonical prefixes. An improvement on a
prefix would improve the full sequence as well.

The first elimination, `trim`, uses only the possible generic mark
rows F. Its test `target(x,y,d)` is necessary for a comparison of
label d from an ordinary point of row x to an end probe Y of row y
in class (i,b). Here a blue comparison must use d = b.

* A blue comparison excludes mark bar(b) at i, since this mark
  forces a hit on every probe of that class.
* A red comparison excludes mark b at i, which would force a
  hit on the opposite side of the component. Wherever x has
  mark d, y must have mark bar(b) by the
  [return-sign rule](../alignment/README.md). This excludes mark d
  at i in x. Equal marks bar(d) at any coordinate are impossible
  by the triangle with that middle sampled last.

The same necessary tests apply to an ordered comparison between
two end probes. Require that each row has some compatible row
in every class at its end, allowing both orders, and some row
on its opposite side with no common red coordinate.

For `signed_targets`, fix a generic sample of a probe P with the
row under test. At P's own end select a target of each sign, and
in each further class forced by a mark bar(b) select a target of
either sign. These targets are actual probes at one fixed ordinary
point. For each, test its required sign from this point and allow
some ordered comparison from it to P. For two selected targets
Y,Z of signs d,r, consider sampling them after that point. If
d = r both ordered comparisons must be blue. Otherwise red from
Y to Z requires sign d and red in the other order requires r.
Check this for every pair. These tests do not prescribe the
ordered sign from P to a target chosen at its sample.

For the six-component calculation, first compute the possible
five-component restrictions. Use the tests above with `span = 5`
and omit the requirement for two signed targets, since these
could lie in the sixth component. Still require targets on
the compulsory classes. The omitted coordinate is zero and
contributes to none of the four label masks. Save each passing
matrix together with all relabellings and reversals, encoded
by the twenty off-diagonal entries as base-four digits with
a leading 1. The hash table compares whole keys. Extend each
canonical passing matrix by a sixth component and require every
other five-component restriction to lie in this table. Then
repeat the tests with all six components and both signed targets.

## Choosing targets

For each ordinary point X and end b, order the n classes on
that end as follows. First take all the compulsory ones, meaning
those where xᵢ = bar(b). In each such class X hits every probe.
Then take the remaining classes. Within each part order by
increasing component index. For each red sign choose a target
in the earliest class where that sign is available.

At a generic sample of a listed end probe, its own component is
the only compulsory one on the opposite end. Both signs are
available there by the [mixed index argument](three.md). Thus we
still obtain the required repetition of the own component.

This choice gives three more necessary tests.

1. If any class on an end is compulsory then the first such
   class occurs in the two entries of q there.
2. No ordered target of a given sign at X is earlier than the
   chosen index for that sign on its end.
3. In every compulsory class earlier than the chosen one for
   sign d, the point hits all probes in sign bar(d). Record
   these additional hits with the chosen ones in `Prof.hits`.

These rules follow the labelling after symmetry reduction. No
symmetry of the selected four-tuple is needed.

## Profiles

A basic profile consists of a mark row and the tuple of four
target indices. For ordinary comparisons `comparison(X,Y,d)`
checks every triangle with a middle sampled last. Also, if
d is red, no recorded target at X of sign d can belong to a
class forced at Y by a mark bar(b). Otherwise taking this target
last gives an illegal red triangle. Check the converse too.

For a comparison to an end profile, `reaches` adds the end
restriction on blue labels. On red it excludes a hit on the
opposite side of any component with a recorded hit
and checks the return-sign rule at all coordinates of the
specified sign. It also checks rule 2 above.

* `assigned` builds sets G of possible generic profiles in each
  end class. Use the own component twice at the opposite end.
  At the same end use the two signs of `target` with possible
  reverse ordered comparisons. Require possible comparisons to
  some member of each class at that end in both orders. Require
  both red directions between ordinary samples for the opposite
  class in the same component, since the two ordered comparisons
  are red with the same sign.
* For a basic profile, `viable` in this stage tests each end
  separately. It checks rule 1 and requires possible profiles for
  the two chosen targets allowing the indicated signs. For distinct
  component indices it checks the two orders of the target probes
  as in `signed_targets`.
* `ordinary` builds arbitrary ordinary profiles. Test `fits`,
  `target` for every chosen index, disjointness of high and low
  targets, `viable`, and a possible ordered comparison to some
  member of each end class. Before generating all ordinary
  profiles, `mids` checks that each Wᵢ can have such a profile
  with its prescribed off-diagonal marks and a blue diagonal mark.
  Each class must have a possible generic profile admitting its
  mark to this middle profile.

The first entries of the resulting profile list are generic
copies, tagged by end class, followed by ordinary copies. To
justify this distinction, after assigning the four targets
consider the basic profiles actually realized generically in
each end class. On the disjoint high and low regions of
[four.md](four.md), give an ordinary point its generic copy
if its basic profile is generically realized on that end.
There is at most one class there, detected by its unique mark b.
Give all other points ordinary copies. Every listed end probe
now has its generic copy, and every point given such a copy
has some listed probe realizing it generically. The tags
place no further restrictions on ordinary comparisons.

## Elimination

As in [four.md](four.md), S holds the remaining profiles, E the
possible generic copies in each class and mid the possibilities
for the middles. The bit sets edge record ordinary comparisons.
The bit sets T record possible ordered comparisons to generic
copies. A deleted ordinary comparison loses its converse, and T
is always restricted to remaining ordinary comparisons.

Require generic copies compatible with each class in both
orders. The prescribed comparisons tested by `flag` are the two
red directions within a reciprocal pair, the blue end comparison
within one class, and the blue end comparison between opposite
ends of different components. Require the ordinary profile to
have its comparison to every middle and a comparison to some
generic copy in every end class. The two chosen same-end targets
must still have compatible comparisons in both orders. A class
with just one candidate forces that generic copy.

After these tests stabilize use two additional edge deletions.

* Given an ordinary red edge X to Y of sign d, consider any
  one of the four chosen targets of X, at end b with sign r.
  Some generic copy Z in its class must admit this comparison
  in T. The comparison from Y to the same target has to be b
  if r = d. If r differs from d it has to be b or d. Check
  this for all four targets and at both endpoints. The bit sets
  `inverse` are the transpose of T for this test.
* For each permitted triangle (d,b,a) on an edge X to Y of
  label d, require an ordinary witness Z of edges X to Z with
  label a and Y to Z with label b. Equivalently, as Z ranges
  over the a-neighbours of X, the union of its bar(b)-neighbour
  sets must contain Y. Test d = 1 and 3, covering the other
  two labels by reversing the edge.

Any unresolved case is printed and produces an error.

## Output

For five components the output is

    2 14 4 4
    3 389 63 57
    4 26535 5140 2639
    5 4953336 927695 221886
    221886 27589 27273 9241 1001995 2022 9166 0

For six components it is

    27602 13135152
    2 14 4 4
    3 389 63 57
    4 26535 5140 2639
    5 4953336 927695 221886
    6 117189265 191521 191521
    191521 1525 1505 1110 288648 5050 1110 0

The six-component calculation starts by printing the numbers
of saved five-component restrictions before and after expanding
the orbits. Each four-entry line gives the prefix length,
the number reaching the symmetry test before any restriction
lookup, the number passing lookup when applicable and symmetry
reduction, and the number also passing `choose`.

The final eight counts are the number of full matrices tested,
the survivors of the mark row test, of `assigned` and of `mids`,
the sum and maximum of profile counts over these survivors,
the survivors before the two extra edge deletions, and the final
number unresolved.
