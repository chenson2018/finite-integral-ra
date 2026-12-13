# Fifteen pairs for reciprocal hits or for red rectangles

A pair H,L of a high and a low probe is reciprocal if [H,L] and
[L,H] are both red, sampling the first argument before the second.
A hit means such a red ordered comparison.

**Reciprocal hits.** From any family of reciprocal pairs one can choose at
most fifteen pairs Hᵢ,Lᵢ such that each H,L in the family satisfies

    [H,Lᵢ] red or [L,Hᵢ] red for some i.

This is the same direction of coverage as in the [three-pair
theorem](fibres.md) for exceptional returns. Here no assumptions
are made on the returns. Each of the two comparisons in the display
can be viewed as a hit by the pair H,L on the selected pair.

**Red rectangles.** Call a pair separated if some nonprincipal W has
[H,W] = < and [L,W] = >. Write R(H,L) if some sets in H and L have
all cross pairs red. In any family of separated pairs one can select
at most fifteen pairs Hᵢ,Lᵢ so that for every high probe H in the
family, R(H,Lᵢ) holds for some i. There is a dual bound for the
low probes, possibly with a different list. This improves the
[sixty-partner bound](staircase.md) using a four-pair test.

## Four pairs

Take four reciprocal pairs Hᵢ,Lᵢ indexed by i from 0 to 3. Assume
[Hᵢ,Hⱼ] blue for all distinct i,j. We claim that for some i > j,

    [Hᵢ,Lⱼ] red or [Lᵢ,Hⱼ] red.

If the four pairs are separated we further claim that for some i > j,

    R(Hᵢ,Lⱼ) holds.

These pairs are reciprocal by [redRectangle](../../UniformRed.lean).
Neither finite check below imposes a comparison between distinct
low probes or a relation between the two red signs within any pair.

## Proof of the covers

On some high region the ordinary red graph admits five colours by
[`upperFive`](../../Spread.lean), also explained in [FiveHigh](../../FiveHigh.md).
Give a high probe the colour whose class belongs to it, which exists
since the region belongs to every high probe. Among high probes of
a fixed colour all ordered comparisons are blue.

For a fixed colour consider the pairs in the family whose high probe
has this colour. Choose a pair, then as long as one exists choose a
pair sending neither kind of mixed hit to any earlier choice. Each
chosen pair covers itself. A fourth choice is impossible by the
claim. This gives at most three choices per colour, proving the
first bound.

For the rectangle bound choose successively, within the same high
colour, pairs whose high endpoint fails R with each earlier low
endpoint. A separated pair itself satisfies R, and the second
four-pair claim excludes a fourth choice. Again three choices
per colour suffice. For either statement a k-colourable high region
gives the bound 3k. Reverse blue to exchange the two ends.

## Verification of the claims

Run `python3 -B fifteen.py` here with Python 3.10+ and python-sat, or
add `--stdlib` to use standard Python only. Keep assertions enabled.
The output gives the counts of generated clauses, retained clauses
and intermediate deductions checked by reverse unit propagation.

    hits 1378925 14601 12099
    rectangle 1112329 19721 20313

The [checker](fifteen.py) uses the [return, sampling and witness
rules](crossing.md) with 28 columns and the same proof verification
procedure as in [threebad](threebad.md). For each i put Hᵢ,Lᵢ,Wᵢ at indices 2i,2i+1,8+i,
using a mixed return on their ordered red contact.
Reverse red to take [H₀,L₀] positive.

In the hits test let dᵢ be [Hᵢ,Lᵢ]. Choose a low conditional companion of Hᵢ of
sign −dᵢ and a high conditional companion of Lᵢ of sign dᵢ.
The signs are measured from the parent. Append each companion
and a middle for its return, in order of the parent index.
The literal `choice(i,d)` tests whether d is the selected sign
at root number i. Both the joint test on this conditional contact
and its return-sign implications are guarded by this literal.
Every return always contributes both coupled blue sides.

Deny the claim by requiring both mixed comparisons from later pairs
to earlier ones blue. Thus for every i ≠ j one order on Hᵢ,Lⱼ
is blue. On these blue samples take ordinary witnesses sending
all four combinations of red signs to the two endpoints. On
each coupled blue side of every return take witnesses sending
the same red sign to both samples, once for each sign. Each time
use the endpoint samples with their generic labels to every fixed
column. Only the resulting triangles at a column sampled last
are required. All ordinary rows may be first samples for the
ordered triangle, joint, return-sign and overlap rules.

In the rectangle test use the specified Wᵢ as return middle by
sampling Hᵢ,Lᵢ,Wᵢ in order. Prescribe the separating marks. Choose
each companion in the sign opposite to that endpoint's own hit on
its partner. The literal `choice(i,d)` now uses the comparison
from root i to its partner, numbered i XOR 1.

For each i > j deny R(Hᵢ,Lⱼ). This gives a joint blue comparison
of label > by [SeparatedPair.blueJoint](../../RectangleCover.lean),
as in the [three-pair argument](staircase.md). Test these six
joint comparisons with probes before or after them. Request the
four signed witness rows just on these six comparisons and the
same common signed neighbours on the coupled blue sides of the
returns. The two tests use 96 and 72 ordinary rows respectively.

## Lean implications

[FifteenPartners.lean](../../FifteenPartners.lean) proves the five-colour
bound at either end and the greedy argument for both relations.
Theorems `fifteenHits` and `fifteenRectangles` take the respective
four-pair rules as hypotheses. Combining the second with
[transfer](../rectangle/transfer.md) gives a [uniform conclusion
on signed tails](../rectangle/tails.md).
