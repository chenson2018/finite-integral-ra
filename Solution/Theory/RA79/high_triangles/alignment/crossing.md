# Two successive mixed hits force mixed reciprocity

Choose either blue direction as < in a nonempty representation of
79₈₃. A **mixed hit** is a red comparison [X,Y] in ordered samples
from opposite ends, X first. We call X,Y reciprocal when both
[X,Y] and [Y,X] are red. Their signs need not be related.

**Theorem.** If there are mixed hits from A to B and from B to C,
there is a reciprocal pair across the two ends. The conclusion does
not specify the pair. Equivalently, if there is no such reciprocal
pair, each probe receiving a mixed hit is silent, meaning that it
sends no mixed hits.

The proof uses the [ordered triangle theorem](../ordered_triangle.md)
and four finite tests in [crossing.py](crossing.py).

## Proof

Suppose there is no reciprocal pair across the ends. Write +1 and
−1 for the two red signs and +2 and −2 for < and >. By reversing
blue and red independently, we may assume A,C are high, B is low
and [A,B] = +1. Number A,B,C as 0,1,2.

* The test `opposite` excludes [B,C] = −1. Restoring the two
  symmetries, any two successive mixed hits must therefore have
  the same sign. The remaining tests use this rule for all their
  probes and impose [B,C] = +1.
* For any high D and low E we obtain the following two implications.
  The test `plus` excludes [D,E] = +1 with [D,B] different from +1.
  The test `minus` excludes [D,E] = −1 with [A,E] different from +1.
  These tests give D,E indices 3,4. There is no requirement that
  D,E differ from A,B,C.
* Now use indices 3,4,5 instead for three high probes with all three
  forward ordered comparisons red. Such probes exist by the ordered
  triangle theorem. The test `triangle` imposes both implications
  on every high D and low E in the test, with 0,1,2 fixed throughout.
  It gives a contradiction for both orientations of the triangle.

This proves the theorem. The first test alone also excludes opposite
signs without any use of the ordered triangle theorem.

## Verification

Run `python3 -B crossing.py` in this directory. This part uses only
standard Python. The three columns count the generated clauses, the
selected subset and the additional clauses verified by unit propagation.

    opposite 459715 1638 680
    plus 1047664 3420 2162
    minus 1190628 1979 790
    triangle 1280964 1544 625

The checker imports the labels, illegal triangles and conflict verifier
from [aligned.py](aligned.py). The compressed JSON file supplies
untrusted data. Selecting a subset only weakens the assumptions.
Each additional clause is checked by unit propagation under its
negation before it is used, and a conflict without extra assumptions
finishes each test.

### Columns and returns

Use the [mixed return and sampling rules](README.md). Start with the
n numbered probes of the given test. Each prescribed mixed hit in
`edges` has its own return, since the two ordered samples give a
joint red comparison. The high and low samples h,l admit a witness
w with h < w < l, giving a middle probe W. This works in either
sampling order of the endpoints.

For each original probe i take both signed conditional companions at
the opposite end. Option 2i takes sign +1, and option 2i+1 sign −1,
measured from the parent. Options 2n+2u and 2n+2u+1 take companions
at the corresponding signs from the new probe of option u below 2n.
Use a return for each of these contacts too. The list `first` consists
of the original returns and those at the first generation of companions.

All these probes, including the middles, are nonprincipal. Impose
one diversity label per entry, the high and low column restrictions,
blue diagonals and all ordered triangle tests. The function `joint`
compares a coupled edge with any probe sampled after it and with any
row sampled before it. Apply it to the conditional contacts and the
blue sides of all returns. For the original ordered contacts these
tests already follow from the ordered triangles. A red mark d at W
forces every high target of that sign to have mark −2 and every low
target of that sign to have mark +2, including the chosen conditional
companions. Finally every mixed pair has at least one blue ordered
comparison by the standing assumption.

### Additional comparisons

On the returns in `first` apply two more rules.

* For each blue side demand both common signed red neighbours as in
  the [common-partner test](common.md). Choose ordinary endpoints of
  the coupled blue side with their generic labels to all fixed probes.
  A common red neighbour receiving sign d from each gives one ordinary
  row z. For each column k both triangles with z and k are imposed.
  This row also obeys the general first-sample restrictions above.
  The witnesses require no comparisons to each other.
* Apply the [overlap rule](../../CrossOverlap.lean). If a,b,c are
  the three columns of a return in any order, and rows i,j give signs
  d,−d on a,c and −d,d on b,c respectively, then [i,j] = d.
  Indeed every ordinary point hits at least one of the three columns.
  If the label between the two samples differed from d, a red witness
  receiving d,−d from them would miss a,b and be unable to hit c
  consistently. This applies to ordered samples and to a fixed
  ordinary witness followed by a probe sample. The rows giving the
  opposite signs on c are necessarily distinct ordinary samples.
