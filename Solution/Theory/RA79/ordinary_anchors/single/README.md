# Excluding four, five and six supports at one end

All three proofs use uniqueness of a high target for each ordinary point and each red sign. They put no restriction on low multiplicities. Read the six-support calculation below for the shared definitions, then [five](five.md) for the changes of representatives and [four](four.md) for families of profiles and the final paired test.

Run the complete [verification driver](all.py) from this directory with Python 3.10 or later and GNU C++17 with libstdc++ on Linux. Keep assertions enabled.

    python3 -B all.py

## Six high supports

**Claim.** Suppose every ordinary point x and red sign d determine a unique unsigned high support among the high probes taking sign d at x. Then the number of high supports cannot be six. No restriction on low supports or their signs is needed.

By [the fixed-anchor argument](../README.md#reduction), failure of a fixed ordinary anchor at the high end implies the hypothesis. Indeed, two high probes with the same red sign at x but distinct supports give the two alternatives at a point in the symmetric difference. Availability of both signs follows from [the extreme point lemma](../../Returns.lean) and the ultrafilter lemma.

To check six alone, run the following command.

    python3 -B verify.py

The driver builds [single.cpp](single.cpp) in a temporary directory. The finite calculation gives six possible profiles of ordinary points and restrictions on the labels between them. The [last argument](#finishing-by-hand) uses only this output and the triangle and witness rules.

## High rows

Use labels 1 and 2 for x→y and y→x, and 3 and 4 for x<y and y<x. Write T(c,b,a) for the legality of a triangle with labels c from x to y, b from y to z, a from x to z. For three red labels this requires c=b≠a, for three blue labels c≠b or c=a. Mixed triangles are unrestricted. Each legal triangle over a given edge has a witness. In particular the red neighbours of a point form a block, meaning that they contain no directed red path of length two. Inside this neighbourhood each red arrow has sign 2 at its source and sign 1 at its target towards the point.

A probe is a nonprincipal ultrafilter on ordinary points. Its column at x is the label from x to a generic sample. For a high probe this lies in {1,2,3}, for a low probe in {1,2,4}. Its unsigned support consists of points with red labels. This too is a block, by testing both endpoints of each edge against the same sample. A profile is a row of column values at a single ordinary point. On a finite list of columns each probe has a generic profile, realized on a large set of samples. The self-label of a probe is blue, since otherwise three successively sampled points would give a monochromatic red triangle.

Suppose there are six high supports indexed 0,…,5. Write S(x) for the set hit by x. At a singleton hit one can realize either sign by choosing the representative. At a double hit all representatives give opposite fixed signs at the two positions. These exhaust the possibilities.

Use [the unsigned family computation](../tails/six.md#all-possible-rows-at-once) only through the end of its “Computation” section. It uses the [signed-tail rule](../../TailForcing.lean) at the high end alone. The driver calls [six_rows.verify](../tails/six_rows.py) to verify that every high class i has exactly one generic unsigned row Sᵢ across all representatives, always a pair. There are six shapes up to renaming. Fix one high probe Hᵢ for each class. The function [sign_matrices](../tails/one.py) assigns signs to each pair both ways and requires T(Gᵢⱼ,Gⱼₖ,Gᵢₖ) for the matrix G of generic high profiles. This triangle comes from sampling the probes in order, with later samples meeting all earlier tests. No converse relation is assumed between Gᵢⱼ and Gⱼᵢ. Only all-red triples need checking as the only blue label here is 3. Simultaneous permutations and global red reversal reduce the list to 13 matrices. We keep the chosen representatives throughout.

## Ordinary edges

The program considers the six high columns, then adds one low column L, and finally a return column W. For any prescribed generic profile g of column j, an actual profile x must have an edge of label x[j] to g. Indeed one can fix an ordinary point realizing x and then take a sample of j in its generic set testing that point.

The functions `edge` and `support` impose the following necessary conditions.

* An edge c from x to y requires T(c,y[j],x[j]) at every column j, by sampling that column last. A red edge sharing a high target is impossible if either endpoint has a singleton. Cyclicity would fix its sign at that target for every representative.
* If x<y, then S(x) is contained in the union of S(y) and all Sᵢ for i in S(y). Indeed for any support containing x but missing y the signed-tail rule puts some whole signed tail at y in that support. A high probe seeing y in this sign concentrates on the tail, since it can test its cutoff in the signed order. Its class i lies in S(y) and its generic row Sᵢ hits the requisite support. This argument also applies when y has a singleton.
* Require edges to the prescribed generic profiles as above and availability of all four labels at each point. Every prescribed generic profile needs a blue edge of label 3 to itself. It occurs on infinitely many points and any two distinct occurrences are blue by their common high sign.
* At a singleton high hit i, require an edge of the opposite red sign to some profile with unsigned high row Sᵢ. Indeed a replacement representative giving that sign exists. Its generic profile on the original list has unsigned high row Sᵢ, since the old and new columns have the same support. No restriction is placed on its signs or its extra coordinates beyond the ordinary tests.
* For each edge c from x to y and each a,b with T(c,b,a), a surviving profile must receive labels a,b from x,y respectively. The witness may have the same profile as an endpoint. The bitset intersections implement this test. Testing c=1,3 suffices by reversal. Remove a failed edge and its reverse together.

Start with all allowed profiles and edges, respecting any earlier bounds on edges between their shorter profiles. Iterate the deletions to stability. Every actual profile and edge survives by induction, since actual witnesses satisfy all the tests.

## A low probe and a return

A low extension specifies the generic high profile of L, its self-label 4 and the labels from the six generic high rows to L. Enumerate the last six labels freely in {1,2,4}. Extend ordinary profiles by all compatible low labels and apply the ordinary tests.

A simultaneous contact of sign d is an ultrafilter on pairs h,l with marginals Hᵢ,L and label d from h to l. Such a contact is mandatory if the generic row of Hᵢ has label d to L, or the generic row of L has label 3−d to Hᵢ. These are the two orders of independent sampling. In either case, or when testing any further prospective contact, choose witnesses h<w<l for the contact pairs. Their middle marginal W is nonprincipal, since a fixed w is excluded by taking h high over w.

For any ordinary x write u,v,t for its labels towards Hᵢ,L,W. The function `opt` uses the following rules.

1. If u,v are both red then u=d and v=3−d by the contact triangle. If t=3 then v is red, since x<w<l<x is impossible. Dually t=4 forces u red.
2. Any red t is opposite to every red sign at x from any representative of either endpoint support. In particular x with singleton high hit i cannot have red t.

For the second rule, suppose a representative of the high endpoint and W both give sign 1 at x. Each z with x→z misses both supports, so its mark to W is 3 and it hits L. For each y blue to x, witnesses of both red signs between y and such z force y to miss L, since membership would force two different roles in the block. Also choose such a z with y<z. If y were blue to W its mark would have to be 3 by y<z and the mark of z. This would force it to hit L. Hence every blue neighbour of x hits W. Take one such y and witnesses p→y→q with p,q both blue to x. This contradicts the block property of W. Red reversal and blue reversal with the endpoints exchanged give the remaining cases. This proof uses no bound at the low end.

For each contact `ret` tries all compatible W labels on the seven prescribed generic rows, then extends ordinary profiles by all compatible W labels. It checks triangles against the prescribed rows and applies the ordinary tests on eight columns. The two decorated generic rows of Hᵢ,L must admit an edge of label d, since the simultaneous samples can lie in their respective generic sets. In the first pass W is used only as a column.

## Projections and contact requirements

For one contact, union the surviving edge sets projected to seven coordinates over the choices for W. The actual choice works for the entire ordinary graph, so all actual edges survive. Intersect these unions over mandatory contacts, repeating the ordinary tests and the projections until stable. Test each other prospective contact separately starting from the resulting restrictions. All low extensions passing the mandatory tests are retained for the next pass.

For each high i and each red d, some low probe L admits a simultaneous contact of sign d. For each h take a low probe M(h) with that sign at h. Sample h from Hᵢ and then l from M(h). The second marginal L is low because each M(h) satisfies every low test. There is a single high profile q which is the generic high profile of M(h) for Hᵢ-almost all h. It is therefore the generic high profile of L too. In particular some ordinary h of generic high profile Gᵢ sees sign d at a low probe M(h) with high profile q. The arrays `matches` and `allowedLow` require these two possibilities with common q, allowing M(h) and L to differ.

For each i,d, union the surviving projections onto the six high coordinates over all low extensions that can realize this contact. Intersect over i,d. Also require that every ordinary high profile has access to both red signs at low probes. If the high edge restrictions shrink, repeat the high tests and low extensions. Each actual high edge survives. A contact mask has bit 2i+d−1 for each possible contact. All twelve bits are necessary. The masks in order are

    195 255 0 60 255 0 60 255 4095 60 0 972 192

Only matrix 8 survives. Its rows, in order, are

    312333 233133 333312 333312 312333 233133

The first pass leaves 72 low extensions and 15 high profiles.

## Second pass

Keep the high profiles, high edge restrictions and low extensions left by the first pass. Repeat the same procedure with two additional tests on each return.

1. Enumerate the generic profile of W among the eight-coordinate profiles with blue self-label. Impose all ordinary tests with this eighth generic profile prescribed too. Require edges h<w and w<l between the respective generic profiles, since the joint triple ultrafilter permits all three generic requirements simultaneously.
2. In `anchorAC`, condition on an ordinary point of each surviving profile x in turn. Slot 0 stands for the chosen point itself. Other slots record an ordinary profile and a label towards that point. Keep only allowed edges that form legal triangles with the point, and use the specified labels on edges incident to slot 0. For each of the eight probes its generic slot has its prescribed generic profile and the reverse of x's label towards the probe. A probe avoids the chosen point by nonprincipality. Iterate the requirements of edges to these slots and of witnesses for every legal triangle over a surviving edge. Slot 0 and all generic slots must remain, with blue self-edges for the generic slots. Project surviving edges back to profiles. If x occurs, fixing an actual point of that profile preserves every actual edge under this projection, including those between other points. The program uses the projection only to restrict edges incident to x, removing x if no red successor is possible. A test with more than 384 slots is skipped, which only weakens the restrictions.

The second pass leaves 27 low extensions and six possible ordinary high profiles. Here is the output with names added. The digits in each hexadecimal string give the allowed labels towards the profiles in the displayed row order. Label c uses bit c−1.

    M₀  333231  ce1d72
    E₂  333312  dceffb
    M₁  331323  2dc7e1
    E₁  233133  efbcfd
    E₀  312333  bfdfce
    M₂  123333  172edc

## Finishing by hand

Distinct points of any one profile are blue because they share a high red sign. Read the row of M₀. Its third and sixth digits 1 and 2 force M₀→M₁ and M₂→M₀. Its fifth digit 7 implies that a blue comparison from M₀ to E₀ is forward. Its second digit e rules out M₀→E₂. These statements hold for every cyclic increment of the subscripts, as checked in [verify.py](verify.py). The permutation (1 3 4)(2 0 5) on the high indices increments the profile subscripts and preserves the high matrix.

Suppose x has profile M₀. Take the following successive ordinary samples, each realizing its generic high profile and testing the indicated earlier points. Indices start at zero.

| Sample | Probe | Profile | Comparisons |
| --- | --- | --- | --- |
| v | H₅ | E₁ | x→v |
| y | H₂ | E₂ | x<y, v<y |
| p | H₄ | E₀ | x<p, y→p |

Since v<y, take a common red source z→v and z→y. We have z≠x by x<y and z≠p by y→p. Also x and z are blue since both point to v. Thus z is neither M₁ nor M₂. Its arrows to v and y exclude E₁ and E₂, and the arrow to y excludes M₀. Hence z has profile E₀ and x<z.

Now take h from H₃ testing x,y,p,z. Position 3 is 2 in M₀ and 3 in E₂ and E₀. Thus h→x and y,p,z<h. Choose a return h<w<x. Each t in {y,p,z} satisfies x<t<h<w<x. It must be red to w, since t<w would give x<t<w<x and w<t would give t<h<w<t. This puts the directed red path z→y→p in the block of red neighbours of w, a contradiction.

Rotation excludes M₁ and M₂ as well. On the three E profiles positions 1 and 2 are always both red or both blue. Their high supports coincide, contrary to the six distinct supports.
