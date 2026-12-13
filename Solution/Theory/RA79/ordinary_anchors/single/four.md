# Excluding four high supports at one end

**Claim.** Suppose at each ordinary point the high probes taking a given red sign have a unique unsigned support. The number of high supports cannot be four. There is no restriction on the number of low supports or on their multiplicities.

Run [four.py](four.py) from this directory with Python 3.10 or later and GNU C++17 with libstdc++ on Linux, keeping assertions enabled.

    python3 -B four.py

The driver uses [five.py](five.py) for the initial enumeration, [single.cpp](single.cpp) with `HIGH_COUNT=4` for tests with at most one low probe, and [pair.cpp](pair.cpp) for the last projection to two low probes. All inputs are generated from scratch.

## One representative of each high class

Use the [label conventions and probe definitions](README.md#high-rows). Assume four high supports A₀,…,A₃, indexed from zero. Fix one high representative Hᵢ per class. A point x has one or two high hits S(x). The two-hit signs are opposite and independent of the representatives. At a single hit either sign is available by changing the representative. Consequently no red edge sharing a high hit can have a singleton endpoint. Write Gᵢ for the high profile of a generic sample of Hᵢ.

The initial steps are the same as in [the five-support argument](five.md), using four positions. They use signed tails, returns to ordinary points, and the ordinary and one-low tests described there. The first one-low pass uses each return middle W only as a column. The code requires the eight contact bits for the two red signs at each of four high representatives, giving mask 255.

There are 6,444 labelled high matrices and 156 orbits under simultaneous permutations and red reversal. After the signed-tail and return tests there are 125. The table gives the input count, the count passing the singleton cover test, and the count after the C++ calculation and checking distinct supports. The repetitions of `high` end when both matrices and ordinary rows stabilize.

    Mode    Input  After covers  Survive
    high      125           120       61
    high       61            61       61
    high       61            61       61
    first      61            61       47
    high       47            37       37
    high       37            37       37
    first      37            37       36

## All representatives of each high class

Normalize a profile by recording a singleton hit as 1 regardless of its sign. Keep both signs in a double hit. Changing representatives leaves this normalized profile unchanged at every point.

Let Fᵢ be the set of normalized generic high profiles of **all** representatives of Aᵢ. For every choice of one row from each Fᵢ, the resulting normalized matrix must occur in the preceding output up to symmetry. Indeed choose one probe realizing each row, then measure all four rows on these chosen columns. Only singleton signs can have changed. For the same reason each actual normalized ordinary profile must remain possible for every such choice.

The function `expand` restores every labelling, including red reversal. Group the signed matrices by their normalized matrix, called the signature. For fixed labelling the function `families` enumerates sets with nonempty Fᵢ whose Cartesian product consists entirely of available signatures. Start from the least row of each set and add rows in increasing order of the pairs (i,row). Each addition only needs the new slice of the Cartesian product tested. Starting once at each signature covers all possible least rows. Taking the least simultaneous permutation and red reversal of each family gives 328 orbits.

Suppose a generic row of class i hits j alone. For each high index k witnessed in a family row missing i, Aₖ is not contained in Aᵢ. For such k other than j take witnesses in Aₖ outside Aᵢ and one generic sample of the given row above all the witnesses. Each of these Aₖ contains a signed tail there. Therefore **for every row** of Fⱼ there is a second row of Fⱼ, possibly identical, whose targets together with the first cover all these k. The first row can be obtained from any chosen representative of j, and the other sign at the sampled point is available from a replacement. The function `covers` reduces the list to 106 families.

For each remaining family keep its possible signed matrices and their ordinary rows. The function `intersect` unions normalized ordinary rows over signings of one signature and intersects these unions over all required signatures. Restrict the original lists to profiles with surviving normalizations. Every required family row has to remain, every generic profile of a signed matrix must occur, and distinct supports must be distinguishable. An empty union for any required signature eliminates the family.

### Two additional tests in family mode

The last lists on an input line to `single.cpp` now give Fᵢ with each singleton listed in both signs. The actual generic row of any representative on the current columns belongs to its list. A singleton row is required only up to its sign. The two changes in family mode are as follows.

* For x<y with two high hits at y, each Aₖ hit by x but missed by y contains a signed tail at y. One of the two target indices of y supplies that sign for every choice of representative. Hence k occurs in **every** row of that target class. In `order` take the intersection of the target sets inside each of the two families, then their union. The singleton test at y is unchanged.
* For each ordinary profile x, each i and each row of Fᵢ, require an edge from x to some ordinary profile having that normalized high row. This is the edge obtained by using a representative of i with that row. The edge label is x[i], except that either red sign is allowed at a singleton hit of i by x. On the receiving profile the low and return labels may vary. The bitsets `required` implement these requests. Separate requests may use different probes.

The ordinary high test, including conditioning on one ordinary point, now runs on all 846 remaining signed matrices counted with their families. There are 55 surviving families, unchanged on a second run over 537 matrices.

For each family it suffices to test **one** required signature against a low probe, provided every remaining signing of that signature is tried. The function `fewest` chooses one with the fewest signings, breaking ties by the number of possible profiles and then lexicographically. In total the first low pass tests 59 matrices. Four families survive.

Three of them contain all rows of both of the following matrices in the indicated positions.

    LEFT    3123 1332 1332 2313
    RIGHT   3231 2313 3231 3123

For the other family use its required signature `3123 3331 1332 3133`. Two signings remain. They both fail the full low test, which includes [conditioning on an ordinary point and prescribing the generic profile of W](README.md#second-pass). There are now three families.

## Purity of the selected high probes

Fix any one of these families and choose eight high probes, two per class i, realizing the rows LEFT[i] and RIGHT[i]. Each of these rows has two red entries. Its labels are unchanged by the choice of target representatives, so even on the eight columns each entry is simply repeated twice. The driver checks that the only possible double-hit profiles of ordinary points are

    3123  1332  2313  3231.

To see the force of the one-low test, consider a fixed choice of four probes, either LEFT or RIGHT. The function `solve` prints two flags in family mode. Both flags are zero on all six tests, one for each matrix in each of the three families.

1. The first flag tests whether any surviving low extension has a double hit in its generic high row q. Therefore **every low probe has a singleton high hit**. For i=0,…,3 write Dᵢ for the group of all low probes with this hit i. These groups classify low probes by their generic high rows. Low probes in a group can have different supports.
2. The second flag tests whether, for some i,d,q with q missing i, both `matches[i][q]` and `allowedLow[Gᵢ][q]` admit d. The first condition records a simultaneous contact of sign d from Hᵢ to a low probe of high profile q. The second records an ordinary point of high profile Gᵢ seeing a low probe of high profile q with sign d. The two low probes may differ.

Call x **pure i** if every low probe red at x belongs to Dᵢ. We claim that each of the eight chosen high probes of class i concentrates on pure i points. This assertion quantifies over all low probes at once.

Indeed, if the claim fails for one of the high probes Hᵢ, on a large set of its samples h choose a low probe M(h) red at h outside Dᵢ. Restrict to h of high profile Gᵢ. By a finite partition we can fix the sign d from h to M(h) and the generic high profile q of M(h) on a large set. In particular q misses i. This gives the `allowedLow` condition by taking any one such h. Now sample h from Hᵢ and then l from M(h), extending M arbitrarily elsewhere. The second marginal L is low since every M(h) is low. Its generic high profile is q, and the samples h,l have joint sign d. This is exactly the `matches` condition. The zero second flag rules it out. No intersection of infinitely many large sets was taken. Use LEFT for its four probes and RIGHT for its four. Membership in Dᵢ is unchanged when switching lists.

Both low signs are available at each ordinary point, so every Dᵢ is nonempty. For every L in Dᵢ its support is disjoint from Aᵢ. In fact a generic low sample has singleton hit i and cannot be red to any point sharing that hit.

## The mixed returns used in the paired test

Choose L in Dᵢ, sample L first and then the first of the two high probes of class i. The endpoints are red since the low generic point hits i. Take a return h<w<l and write W for its middle marginal. Use the [return and overlap rules](README.md#a-low-probe-and-a-return). A mark refers to the label from a point towards W.

Whenever x sees W and another probe in the same red sign, the latter probe's generic mark is 4 if high and 3 if low. This is the [signed-neighbourhood observation](five.md#returns-to-an-ordinary-point) and its dual. Both apply since there are fixed points p,q with w<p and q<w generically. Without a mark 4, the supports of W and L would cover the base. Without a mark 3, those of W and the high endpoint would cover it. Both are impossible by the two-block obstruction.

Two further consequences give the restrictions in [pair.cpp](pair.cpp).

* **Mark 4 is equivalent to membership in Aᵢ.** The forward implication holds for every mixed return. A singleton at i cannot have a red mark by the overlap rule and cannot have mark 3 by disjointness. For a double hit at i and k, the four displayed ordinary double profiles and the two matrices show that some chosen high representative of k misses Aᵢ generically. A red mark would have to be opposite to the label at i and therefore equal to the label at k. By the preceding observation that representative would have generic mark 4, forcing it to hit Aᵢ. Thus the mark is 4 in this case too.
* **Every pure i point has mark 3.** Such a point hits a low probe in Dᵢ and therefore misses Aᵢ. If its mark were red d, take a low probe K seeing it in sign d. Purity puts K in Dᵢ. Its generic sample hits Aᵢ, so has mark 4, whereas the signed-neighbourhood observation forces mark 3. Hence a pure i point has mark 3 and hits L.

In particular both chosen high probes of class i have red labels to every L in Dᵢ and mark 3 for this return. Chosen high probes of other classes have blue labels to L by their own purity. For a low probe in a different group its mark is allowed to be red or 3, subject to the ordinary tests.

## Two low probes

Suppose for distinct i,j that a low probe of Dᵢ has a blue label towards a later low probe of Dⱼ. This label is 4. Take the eight high columns in class order, LEFT then RIGHT within each class, followed by these two low probes. The program tests all twelve ordered choices of i,j. For each one it tries

* the two signs to the high representatives at each low sample, independently, giving 4 choices per low row,
* the signs from the two high representatives of each of i,j to the low probe in their own group, giving 16 choices in all,
* the reverse sampling order of the low probes, with label 1, 2 or 4.

All other entries follow from the chosen probes, their blue self-labels, and purity. This gives 12 × 4 × 4 × 16 × 3 = 9,216 cases.

The ordinary high profiles are the four double rows with duplicated entries and 16 singleton rows with arbitrary signs at their two positions. Extend each with the two low labels in {1,2,4}, respecting the disjointness of the low support from its corresponding high support. Require the edges to the ten generic rows. On each edge require legal column triangles and the singleton restriction for a common high target. Remove missing incident labels, missing required generic edges and unsupported legal witness requests, retaining all generic rows with blue self-edges. This test uses only these necessary conditions.

For each of the two low probes separately take the mixed return above. The function `enumerate` tries its marks at all ten generic rows, imposing the return rules, purity, the signed-neighbourhood observation and ordered triangles. Decorate ordinary profiles with all compatible marks and repeat the edge and witness tests. Project surviving edges back to ten columns, taking a union over mark choices for the return, then intersect for the two returns. Repeat until stable. A genuine representation has a fixed middle column for each chosen return that works on the whole ordinary graph, so every actual edge survives. The bounds of 180 ordinary profiles and 360 decorated profiles follow from the 20 high rows, nine pairs of low labels and at most two marks per profile.

Every ordered pair has zero survivors. Thus selecting one low probe from each Dᵢ would give red comparisons between different groups in every sampling order. In any fixed order of four samples, let the first two have label d. The triangles of the first two with each later sample force the two labels from the first sample to the last two both equal to the opposite of d. Their own triangle with the first sample cannot be cyclic. This contradicts the red triangle rule and excludes four high supports.
