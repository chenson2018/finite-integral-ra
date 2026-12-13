# A finite list of partners for all separated high probes

Call a high probe H and a low probe L **separated** if some
nonprincipal W satisfies

    [H,W] = <,    [L,W] = >.

Brackets denote sampling the first probe before the second.
At least one such pair exists by the [middle theorem](../rectangle/bridge.md).

Write R(H,L) when some A in H and some B in L have **all** cross
pairs red. This is a weaker requirement than separation. We do
not assume the red sign constant. Separation implies R by
[redRectangle](../../UniformRed.lean).

**Theorem.** There is a list of at most 60 low probes such that
every high H belonging to any separated pair satisfies R(H,L)
for some L on the list. Each listed L itself belongs to a
separated pair. The set in L used in R may depend on H. The
same result holds with the ends exchanged. With n ordinary
red graph colours the bound is 2n(n−1).

## Three pairs

Consider separated pairs Hᵢ,Lᵢ with middles Wᵢ for i = 0,1,2.
Suppose all ordered comparisons between the high probes are blue,
and likewise between the low probes. Assume

    R(H₀,L₁), R(H₀,L₂), R(H₁,L₂) all fail.

There are no requirements in the other three positions. Put
dᵢ = [Hᵢ,Lᵢ], necessarily red. We claim

    d₀ = d₁ ≠ d₂.

The reverse comparisons [Lᵢ,Hᵢ] need not be the converses of dᵢ.

For each i < j there is a joint comparison of Hᵢ,Lⱼ with label >.
Indeed the complement of red meets every product of a set in Hᵢ and
a set in Lⱼ. Extend the product filter together with this complement
to an ultrafilter on pairs. The marginal ultrafilters must be Hᵢ,Lⱼ.
On opposite extreme regions for the test in [uncovered](../../Extremes.lean)
any nonred pair has the indicated direction. This gives the joint
comparison even if both ordered entries are red.
See `SeparatedPair.blueJoint` in [RectangleCover](../../RectangleCover.lean).

For each i the comparisons with Wᵢ in the statement give a mixed
return. Sample Hᵢ then Lᵢ then Wᵢ. The first two samples are red
and the last is between them in blue. Thus all the
[return rules](README.md) apply. Reverse red so that d₀ is +.
The three checks below exclude sign lists (+,−,+), (+,−,−)
and (+,+,+), proving the claim.

## Two choices per pair of colours

Give each probe the unique colour whose class belongs to it.
Such a class exists since there are only finitely many colours.
A red ordered comparison forces distinct colours, so the colours
of a separated pair are distinct. Fix an ordered pair of colours
and consider all separated pairs of those colours. The same-end
comparisons in this collection are automatically blue.

* Suppose there are two pairs numbered 1,2 with d₁ = d₂ for which
  R(H₁,L₂) fails. Then L₁ and L₂ cover the entire collection.
  Otherwise an uncovered pair numbered 0 would contradict the
  three-pair claim.
* If there are no such pairs, for each sign occurring choose any
  pair with that sign. Its low probe covers every high probe
  occurring with the same sign.

Taking the union gives at most 2n(n−1) partners. The proof from
the three-pair implication `StairRule` is formalized as
`coverSeparated` in [RectangleCover](../../RectangleCover.lean).
The theorem `sixtyPartners` uses the [six-colour bound](../../Chromatic.lean).

## Verification of the three-pair implication

Run `python3 -B staircase.py` in this directory. The [checker](staircase.py)
uses [aligned.py](aligned.py) to verify the [certificate](staircase.json.gz)
by reverse unit propagation. The counts give all generated clauses,
retained clauses and intermediate deductions.

    alternating 47641 819 418
    change 50353 903 479
    constant 143529 1925 1670

Number Hᵢ,Lᵢ,Wᵢ by 3i,3i+1,3i+2. For each option 4i+r take a
conditional companion at the opposite end, from Hᵢ if r is 0 or 1,
from Lᵢ if r is 2 or 3. The sign from the parent is positive for
even r and negative for odd r. Append the companion and its middle.
Apply the ordered triangle rules, joint tests on the three
cross comparisons, the companion contacts and both blue sides of
each return, and the return-sign rules for ordered and conditional
targets. In the constant case also use the
[overlap rule](../../CrossOverlap.lean) on probe rows.

For a witness (h,l,u,v) take a joint blue pair at columns h,l
with the generic comparisons to all columns. Choose an ordinary
point sending signs u,v to those two samples. All four choices
are legal on a blue pair. The row of this point must give legal
triangles with the two samples at every subsequent column.
No ordered comparison from this witness to an independent
sample at h or l is prescribed.

| Signs | Options | Witnesses |
|---|---|---|
| +,−,+ | 4,7,9,10 | (0,7,−,+) |
| +,−,− | 4,7,8,11 | (0,7,−,+), (3,7,+,−) |
| +,+,+ | 2,5,6,9,10,11 | (0,4,−,−), (0,7,−,+), (3,7,−,−) |
