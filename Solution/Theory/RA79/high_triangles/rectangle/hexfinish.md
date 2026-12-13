# Excluding the mixed six-cycle

The bipartite graph of [mixed red contacts](reciprocity.md) between
high and low probes **has no induced six-cycle**.

Suppose otherwise. The [six-cycle classification](hexextra.md) gives
eight nonempty classes of probes. In order they are H₀,H₁,H₂,
L₀,L₁,L₂,P,Q. The first six are the cycle classes and the last
two form a complete component. In this proof the same letters denote
arbitrary representatives of their classes. An entry [X,Y] samples
X first and Y second.

## Comparisons to the six cycle classes

In the notation and orientation of the classification, the labels
from the eight probes to the six cycle probes must have one of
these two tables. The columns follow the displayed row order up
to L₂.

    H₀   < − + + > −       < − < + > −
    H₁   < < < − + >       < < < − + >
    H₂   < + < > − +       − + < > − +
    L₀   − + < > > +       − + < > − +
    L₁   < − + + > −       < − + > > −
    L₂   + < − > > >       + < − > > >
    P    + < − > > >       + < − > > >
    Q    < < < − + >       < < < − + >

The first test below proves this assertion for a choice of one
probe from each class. Changing a single representative preserves
the oriented cycle and the rotation of P,Q by the classification.
It cannot switch the two tables. They differ in the comparisons
of H₀ with H₂ and also of L₀ with L₁, and at least one of these
pairs stays fixed. Thus all entries hold uniformly between classes.
For two representatives of a single class the blue diagonal entry
also holds by [independence for equal neighbourhoods](blocks.md).

## Ordinary profiles

Let t be either table, and number its rows from zero.
Record an ordinary point x by eight sets Xᵢ, each containing **all**
labels from x to the probes in class i. The following are necessary.

* Each set is nonempty and contained in the two red labels together
  with the blue direction towards that end. Each red sign occurs in
  some set at each end by the [extreme neighbour property](../../Returns.lean).
* For different indices i,j with j a cycle index, any choices in
  Xᵢ and Xⱼ must give a legal triangle with entry tᵢⱼ. Indeed the
  probes realizing the choices can be sampled in that order.
* X₆ and X₇ cannot both contain red labels. This is the
  [no common hitter property](complete.md)
  for a single complete component. Only the direct argument for one
  component is needed, independently of the number of components.
* Suppose i,j name a high and low cycle class with a red crossing
  and Xᵢ contains < while Xⱼ contains >. Choose probes realizing
  these blue directions and take a separator for their crossing.
  The mark of x there cannot be blue. Mark > would force x to
  hit the chosen high probe, and mark < the chosen low probe.
  If the mark is red d, every high target of x in sign d has
  mark > and every low one mark < by the
  [return-sign rule](../alignment/README.md). In particular **every**
  class k with d in Xₖ has a red entry tₖᵢ if high or tₖⱼ if low.
  The checker requires such a sign for each indicated pair i,j.

These tests leave 66 profiles for either table.

## Ordinary comparisons

For an ordinary comparison of label d from a point of profile X to
one of profile Y, consider a class i. For each label a in Xᵢ there
must be a label b in Yᵢ making a legal triangle on d. Indeed take
one probe giving a and use its comparison from the other point.
The same condition holds starting with any b. Retain exactly the
profile comparisons passing these tests in every coordinate.

Now for each retained comparison d and each legal triangle demand
on d, there must be a profile Z with the required comparisons from
both X and Y. The witness axiom provides such a point whenever the
comparison occurs. Delete all comparisons failing some demand and
repeat until stable. No actual comparison can be deleted. Both
tables lose every comparison, impossible since the six-cycle
already supplies distinct ordinary points.

## Lean proof

[HexagonExternal.lean](../../HexagonExternal.lean) uses the first four
tests of the [external probe argument](hexextra.md). Exchange ends
and signs and rotate to give a high P missing every cycle low and
hitting H₀ positively. Choose any separated partner Q for P.
[HexagonFrame.lean](../../HexagonFrame.lean) calls this a frame.

The [new tests](../lean/hex_table.py) use a separator at P,Q and
the six cycle separators. For each blue side allow witnesses receiving
each red sign combination. Use the [same-colour exclusions](../../HexagonColours.lean)
on all rows. Then either the first displayed table holds, with H₁
hitting P and L₂ hitting Q, or

    [P,H₂] = −,    [H₀,H₂] = <,    [H₂,H₀] = −.

In the second case reflect the cycle by replacing Hᵢ with H₂₋ᵢ
and Lᵢ with L₁₋ᵢ and reverse red. This is another frame. The
second case cannot recur since the new [H₂,H₀] is blue. Hence we
may use the first table throughout.

Define a class by the end and the six entries of a row. At one
arbitrary end probe, take two conditional companions of opposite
signs at the other end. The high and low tests show that the probe
belongs to one of the four listed rows for its end. The four pair
tests then take two arbitrary class members and force the prescribed
entry whenever the column belongs to the first six classes. Finally
the outside test excludes an ordinary point hitting members of
both classes 6 and 7. These statements are assembled in
[HexagonTable.lean](../../HexagonTable.lean). The proof does not
need to classify all components of the graph.

Use the [ordinary profile constraints](../../HexagonConstraints.lean)
above and retain only coordinates H₀,H₁,H₂,L₀,L₁.
[HexagonAllowed.lean](../../HexagonAllowed.lean) verifies that the
restriction must be one of [eighteen rows](../../HexagonProfiles.lean).
Matching at these five coordinates alone leaves 784 possible ordered
comparisons. Successive witness tests reduce the counts to 242, 68,
60, 36, 4 and 0. [HexagonElimination.lean](../../HexagonElimination.lean)
proves the resulting contradiction, and
[HexagonWitness.lean](../../HexagonWitness.lean) supplies every witness
and matching condition from the representation after either sign reversal.

## Verification

The first part of [hexfinish.py](hexfinish.py) uses the
[sampling rules](../parallel/turns.md) without overlap. Put the
eight probes in the indicated order. Append a separator at P,Q,
then six more for the cycle edges in lexicographic order of high
and low indices. Use both blue sides of each return. At a cycle
edge also use the prescribed red sign, which occurs on ordered
sampling. The zero at P,Q omits that sign. All separators have
the stated two marks by their choice.

Impose the cycle orientations and mixed misses, the two rows of
P,Q and the extra hits from H₁ to P and L₂ to Q, all from the
classification. On each of the fourteen blue sides take ordinary
witnesses receiving each of the four red sign pairs. Each demand
uses its own samples of the endpoints with their generic labels
to the columns. For each ordered comparison to a column, including
those from the witnesses, forbid a red comparison between points
with different signed hits in the same colour class at a common
end, as in [tests 2 and 3](nohex.md). Finally deny the two displayed
tables on the six original probes.

Run `python3 -B hexfinish.py` here with standard Python. The first
line gives the number of generated clauses, retained clauses and
deductions checked by [unit propagation](../matching/octahedron.py)
in the [certificate](hexfinish.json). Each following line gives
the profile count, the initial comparison count and the counts
after successive simultaneous deletions.

    177198 1364 583
    66 10040 1960 460 316 180 16 0
    66 10040 1960 460 316 180 16 0
