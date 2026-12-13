# Three reciprocal pairs with no other ordered hits

Suppose that high probes Hᵢ and low probes Lᵢ, indexed by i = 0,1,2,
satisfy both conditions below.

* Hᵢ and Lᵢ hit one another in both sampling orders.
* All ordered comparisons between different pairs are blue. This
  includes comparisons between probes at the same end.

Write [X,Y] for the comparison sampling X first, with + and − for
red signs and < and > for the blue directions. At any probe T put
S(T,r) = {x : [x,T] = r}, a set of ordinary points.

**Common sign.** There is a single sign d such that for all i,

    [Hᵢ,Lᵢ] = d,     [Lᵢ,Hᵢ] = −d.

**Inclusions.** Suppose some mixed return from Hⱼ to Lⱼ has middle Wⱼ
with [Hⱼ,Wⱼ] = < or [Lⱼ,Wⱼ] = >. Then at least one of the following
holds.

* S(Hᵢ,d) ⊆ S(Lᵢ,−d) for all i.
* S(Lᵢ,−d) ⊆ S(Hᵢ,d) for all i.

Only one blue comparison is required. No restriction on the joint
sign in the return is needed. In particular the conclusion applies
if any of the three pairs has no joint triangle of end probes, by
the [incident argument](../incident/README.md).

**Red edges.** Under the same blue mark hypothesis, if
x ∈ S(Lᵢ,d), y ∈ S(Lⱼ,d) and x sends d to y, then x ∈ S(Lⱼ,−d).
The dual statement interchanges H,L and reverses d.

## Proof

Take mixed returns with middles Wᵢ, using the specified return if
one is given. If i and j differ, both Hᵢ and Lᵢ have red marks at Wⱼ.
Indeed a mark < forces a hit on Lⱼ and a mark > forces a hit on Hⱼ,
by the joint blue sides of the return. Sampling Wⱼ after Hᵢ,Lᵢ in
either order therefore forces [Hᵢ,Lᵢ] = −[Lᵢ,Hᵢ]. If the signs from
high to low are not all equal, permutation and red reversal give
the list −,+,+. The test `signs` excludes this list.

For the inclusions normalize d to + and take [H₀,W₀] = <.
We may do this by permuting the pairs, reversing blue if necessary
to exchange the ends, and orienting red at the end. Exchanging the
ends also exchanges the two alternatives.

At any i an ordinary point hitting both Hᵢ and Lᵢ must send + to Hᵢ
and − to Lᵢ, by sampling those columns in that order. If both
inclusions fail there are ordinary x,y and indices i,k with

    [x,Lᵢ] = −,     [x,Hᵢ] = <,
    [y,Hₖ] = +,     [y,Lₖ] = >.

Here i and k may coincide. The test `nesting` excludes this.
This proves the inclusions with the same direction for all indices.

For the red edge statement take d positive. The indices must be
different since a single sign class is independent. Renumber them
1 and 2, leaving the location of the blue mark unspecified. If x
hits L₂ then sampling L₂ after x,y gives the prescribed sign by
cyclicity. The test `edge` rules out the remaining case where x
misses L₂. Reversing the ends gives the dual statement.

In particular, if x ∈ S(Lᵢ,d) hits Hⱼ then x sends d to Hⱼ and
−d to Lⱼ. Indeed j must differ from i by cyclicity. Take a generic
ordinary y from Hⱼ. Then y belongs to S(Lⱼ,d) and misses Lᵢ.
The sign from y to x cannot be d by the red edge statement, so
x sends d to y. Apply that statement again.

## Colour consequence

Under the hypothesis of the inclusions **five colours suffice for
the whole red graph**. At any i the three supports of Hᵢ,Lᵢ,Wᵢ
cover the ordinary points by the [mixed return rules](README.md).
Each sign at each of these columns gives an independent set.
By the inclusion one of the six sets can be omitted.

Equivalently, the six-colour alternative `ExactPalette M 6` of
[`rangeOfColours`](../../Chromatic.lean) requires every return for
all three pairs to have both endpoint marks red. Indeed
[`outsideTwo`](../../Chromatic.lean) gives a red edge outside any two
blocks. Each unsigned support is a block by red cyclicity. Taking
the two other supports in the cover, the endpoints outside them must
hit the remaining column with opposite signs. This is impossible for
the column whose sign can be omitted. The conclusion leaves the
four- and five-colour cases open.

## Reproduction

Run `python3 -B nested.py` here with standard Python and assertions
enabled. The output gives generated clauses, selected clauses and
extra clauses checked by reverse unit propagation.

    signs 50436 524 254
    nesting 156303 1221 556
    edge 169021 1390 668

The [checker](nested.py) regenerates the formulas, then uses
[aligned.py](aligned.py) to verify a contradiction from the selected
clauses. The selections and intermediate clauses are untrusted.

Use the [sampling and witness rules](crossing.md) with Hᵢ,Lᵢ,Wᵢ at
indices 2i, 2i+1, 6+i. For option u take a conditional companion
of the root numbered ⌊u/2⌋, at the opposite end with sign + from
that root for u even and − for u odd. Append the companion and
then a middle for that contact. Apply ordered triangle tests, the
joint tests on each companion contact and on both blue sides of
every return, the return-sign rule and the overlap rule. For the
three original pairs only their ordered signs are imposed. No
condition identifies their joint samples with their ordered ones.

* For `signs` take options 0,5,10. Use an ordinary witness receiving
  + from both samples of the joint blue side on columns 5 and 8.
* For `nesting` take options 1,2,5,6,9,10. Use ordinary witnesses
  receiving − from columns 2 and 7, and + from columns 3 and 7,
  each on the corresponding joint blue side. Include the two
  ordinary rows x,y from the proof. Variables 1 through 3 select
  an index i and variables 4 through 6 select k. Requiring at
  least one selection of each kind suffices.
* For `edge` take the same options and the same two joint blue side
  witnesses as for `nesting`, together with witnesses receiving −
  from columns 0 and 6, and + from columns 1 and 6. Require one
  of the six endpoint marks at its own middle to be blue. Use
  ordinary x,y with [x,L₁] = +, [x,L₂] = > and [y,L₂] = +.
  Check their positive red edge to each column sampled last.

All ordinary rows obey the same restrictions as first samples,
including comparisons with joint pairs sampled after them. The
only imposed comparison between ordinary rows is the specified
edge from x to y in the last test.
