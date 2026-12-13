# Three pairs cover reciprocal pairs with an exceptional return

Write [X,Y] for the comparison sampling X first. A hit means a red
ordered comparison. Call a high-low pair H,L reciprocal when the
two ordered comparisons are red. A mixed return with middle W
separates the pair if [H,W] = < and [L,W] = >. Call any other
return exceptional.

**Cover.** In any family of reciprocal pairs admitting exceptional
returns, one can choose at most three members such that every
member sends a mixed hit to a chosen one. Here sending a mixed hit
from H,L to H′,L′ means that H hits L′ or L hits H′. A reciprocal
pair sends a mixed hit to itself.

The following stronger obstruction gives a greedy construction. It
is impossible to have four such pairs Hᵢ,Lᵢ in order with

    [Hᵢ,Lⱼ] and [Lᵢ,Hⱼ] blue whenever j < i.

Indeed, successively choose a member sending no mixed hit to any
earlier choice, as long as one exists. The displayed obstruction
prevents a fourth choice, proving the cover. The obstruction itself
follows from the stronger structure below.

## Induced matchings

Suppose the given reciprocal pairs form an induced matching, meaning
that Hᵢ,Lⱼ are not reciprocal for any distinct i,j. This allows a
one-way hit, and all comparisons within either end are unrestricted.

Choose an exceptional return for each pair, with middle Wᵢ.
The ordered signs are opposite by the
[equal-sign theorem](../parallel/README.md). Write dᵢ = [Hᵢ,Lᵢ].
Choose a red mark, which must be −dᵢ at Hᵢ or dᵢ at Lᵢ as in the
[three-pair bound](threebad.md). If both are red, either choice
works. The sign and chosen endpoint give four types.

| Type | dᵢ | Chosen endpoint |
|---|---|---|
| A | + | Hᵢ |
| B | + | Lᵢ |
| C | − | Hᵢ |
| D | − | Lᵢ |

Declare each index related to itself. Two distinct indices are
related if they have the same type and satisfy the following rule.

* For a high chosen endpoint require [Lᵢ,Hⱼ] = [Lⱼ,Hᵢ] = −dᵢ.
* For a low chosen endpoint require [Hᵢ,Lⱼ] = [Hⱼ,Lᵢ] = dᵢ.

**This is an equivalence relation with at most three classes.**
Inside any class each pair sends a mixed hit to every other, and
the reverse sampling orders of the specified hits are blue by the
induced matching hypothesis. If there are three classes then all
mixed comparisons across different classes are blue.

To prove the assertion, the relation is symmetric by definition.
For transitivity consider distinct indices 0,1,2 with 0 related
to 1 and 1 to 2. They have the same type, which we may take to be A.
Indeed, red reversal changes the sign and reversing both
blue and red exchanges the chosen end while preserving dᵢ.
Both operations preserve the relation. The `transitive` test proves
[L₀,H₂] = −. Exchange 0 and 2 for the other hit. This proves
transitivity.

Next take three pairwise unrelated indices. Permutation and the two
reversals reduce their types to AAA, AAB, AAC, AAD or ABC. With
a repeated type send it to A. With three different types send the
absent type to D. The five tests with these names show that every
mixed comparison across those three pairs is blue.

Four different classes would therefore give four representatives
having all mixed comparisons between different pairs blue. This
contradicts [the bound for that case](threebad.md). With three
classes, applying the same triple rule to arbitrary representatives
gives the stated blue comparisons.

Finally, the four pairs in the displayed obstruction form an induced
matching, and every two are unrelated because a later pair sends no
mixed hit to an earlier one. This would require four classes.

## Verification

Run `python3 -B fibres.py` with Python 3.10+ and python-sat, or
`python3 -B fibres.py --stdlib` with standard Python only. Keep
assertions enabled. The output gives the generated clause count,
the retained count and the number of deductions checked by reverse
unit propagation.

    AAA 511177 6166 4763
    AAB 511175 5712 4340
    AAC 511175 6871 5896
    AAD 511175 7338 5851
    ABC 511174 7559 6077
    transitive 511178 648 421

The [checker](fibres.py) uses the [same sampling rules and
verification procedure](threebad.md) with three pairs. Hᵢ,Lᵢ,Wᵢ
have indices 2i,2i+1,6+i. The conditional companions at Hᵢ,Lᵢ
have signs −dᵢ,dᵢ respectively. Each comes with a mixed return,
giving 21 columns and nine returns in total.

There are 36 ordinary witness rows for the two common signed red
neighbours of each blue side of each return. There are also four
ordinary rows for each of six pairs Hᵢ,Lⱼ with i and j different.
At least one sampling order on that pair is blue. Choose the samples
in a blue order, satisfying their generic comparisons to all fixed
columns. For each choice of red signs choose an ordinary point
sending those signs to the high and low samples respectively.
Either order supplies the same tests on these witnesses. The total
row count is 81. Overlap and return-sign rules are applied to every
return.

In the first five tests, forbid relatedness and require at least
one off-diagonal mixed hit. In the last test impose the four
specified hits from relatedness along 0,1,2 and deny the claimed
negative hit from L₀ to H₂.
