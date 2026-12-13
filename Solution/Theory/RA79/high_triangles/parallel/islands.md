# Long path components and isolated edges

In the [reduced forest](nosquare.md), an isolated edge means a
connected component with exactly two vertices. The length parameter
below counts vertices, including both ends, of a longest path within
one component.

* A component with parameter 7 or 8 and an extra leaf cannot coexist
  with even one isolated edge.
* A component with parameter 7 or 8 cannot coexist with two or more
  isolated edges.
* Neither the seven-vertex path nor the eight-vertex path together
  with one isolated edge can be the whole graph.
* A component with parameter 6 cannot coexist with three or more
  isolated edges.

These claims use the [shape of the components](forest.md). For n = 6
there is no extra leaf. For n = 7 or 8 there is at most one, attached
at vertex 3 after numbering along the path from zero, reversing it
if necessary. Exchange ends so that vertex 0 is high. In all cases
the [leaf sign rule](../rectangle/leaves.md) allows reversing red
to make the internal steps from 1 to 2 and 2 to 3 positive in path
order.

## Ordered tests

Choose one arbitrary representative probe from each designated class.
In tests `7L` and `8L` take the path with one extra leaf and
one isolated edge. In `72`, `82` and `63` take the path without
extra leaves and respectively two, two and three isolated edges.
Each test yields a contradiction. No assumption on additional
components is needed. This proves all but the third claim.

For the remaining tests take a single path and a single isolated
edge as the entire graph. The last two internal steps from n−4 to
n−3 to n−2 have a common sign in path order by the leaf sign rule.
When n is seven this must be positive. Indeed at vertex 3 the two
partner classes are 2 and 4. The joint signs to class 2 are negative
so the positive conditional companion on the opposite side must
belong to class 4, by [reciprocity](../rectangle/reciprocity.md).
Thus the sign to 4 is positive.

* In tests `8+` and `8-` the suffix gives the second sign. The
  tests bound the ordered comparisons between any two distinct
  classes on the same side. In `TABLES` the bits of each digit in
  row i and column j allow, respectively, positive (1), negative
  (2), and the blue label towards that end (4). Ignore the entries
  on the diagonal and across the ends. The tests exclude the
  disjunction of all disallowed entries.
* In test `7X` fix an arbitrary ordinary point x. Its ordered row
  to the nine representatives belongs to the 115 vectors listed
  in `VECTORS`. The test excludes a row outside that list.

### Clauses

The [checker](islands.py) follows the
[ordered sampling tests](paths.md#finite-verification). Take
the path vertices, then the extra leaf if present, then each
isolated edge high first. Add a separator on each edge, taking
them in path order, then the extra leaf edge if any, then the
isolated edges. Require the separating marks and both coupled
blue sides. For `7X` append four targets of x in order high +,
high −, low +, low −, by the [extreme neighbour property](../../Returns.lean).

At each representative and each added target append conditional
companions in both signs at the opposite end, each followed by
its mixed return. Require all mixed comparisons reciprocal in
redness and every conditional pair red. If a conditional sign
differs from the ordered sign from the parent, both signs occur
jointly, hence the marks of the parent and companion at that
middle must separate by the [local return result](local.md).
Apply the leaf sign rule to every path of three edges starting
at a leaf among the initial representatives.

Assign classes to all target and companion probes. A target can
be in any class on its side in `7X`. A companion belongs to a
neighbour class of its parent. The clauses need only require at
least one possible choice and impose the consequences of each
choice. Opposite-end redness is prescribed by the chosen classes,
and comparable neighbourhoods at the same end force both orders
blue by [independence](../rectangle/blocks.md). For the two sides
of each isolated edge no ordinary row can hit probes of both
sides by the [complete component argument](../rectangle/complete.md).

Finally take ordinary witnesses on blue pairs, as in the path
tests. The pairs used are the two blue sides at initial
separators and missing mixed edges on representatives. Each
demand can use fresh samples with their generic comparisons to
all chosen probes.

## Profiles for the two-component cases

Use the ordinary profiles, generic profiles and comparison tests
of [the connected case](short.md). For each ordinary x let Xᵢ
be the set of labels from x to all probes of class i. Impose the
same rules for the isolated edge as for any other edge and
additionally forbid a simultaneous hit to its two sides. In `7X` every
member of the Cartesian product of the nine sets Xᵢ belongs to
`VECTORS`, since the representatives can be chosen independently.
In the eight-vertex cases use the tables above. Thus every pair of
labels from x to probes on the same side must allow a legal
triangle in the indicated sampling order.

As in the connected case suppose x has blue labels to H and L
from adjacent high and low classes h and l. The mark at a separator
must be a red sign d. Every target P of x in sign d on the high
side has mark >, forcing [P,H] red, and dually every low target
Q in that sign has [Q,L] red.

* A class that is forced to miss the corresponding endpoint in
  the ordered table cannot supply a target in this sign.
* For every k with d in Xₖ, require some generic profile Y of k
  reachable from X by a comparison of label d and having a red
  label to the corresponding endpoint class. Indeed take a
  target of that sign from k and sample its generic profile.
  Its ordered red comparison just established gives the
  required red label of Y.

At a generic profile X of class k, the coordinate of a comparable
class is the singleton blue label. Any red label there would
allow a conditional choice of target yielding a joint red contact
between comparable classes. This uses the same conditional
selection as in [the connected case](short.md). Furthermore the
ordered comparisons from a probe of this profile to a representative
of every class j have to obey the tables. Require some such label
in Xⱼ and a surviving comparison of that label to a generic
candidate for j. Sampling the original probe twice also requires
a blue comparison in its end direction from X to itself.

The [profile checker](island_profiles.py) removes profiles and
comparisons failing these conditions or the witness requirements
from the connected case. No realized profile or comparison is
lost. In each case some class runs out of generic candidates.

## Verification

Run `python3 -B islands.py` and `python3 -B island_profiles.py`
in this directory with standard Python. The first command checks
the [certificates](islands.json.gz) by [reverse unit
propagation](../matching/octahedron.py). Each line gives the
case, retained witness requests, generated clauses, retained
clauses and deductions. The second command gives the successive
numbers of ordinary profiles.

    7L 20 2289505 1732 975
    8L 22 3066041 1446 621
    72 74 4743894 7304 5529
    82 69 5717690 7688 5460
    63 54 4910015 8457 7866
    7X 47 5413557 5847 5108
    8+ 60 3469478 5211 4450
    8- 29 2554947 2334 1486
    7X 211 203 71 36 20
    8+ 214 80 0
    8- 2031 1039 0
