# Two possible shapes for a forced infinite blue matching

In any representation there are disjoint pairs (xᵢ,yᵢ) with xᵢ<yⱼ exactly for i=j and fixed labels for all four comparisons between pairs i and j whenever i<j. Moreover at least one of the following shapes occurs.

* The two chains run in opposite blue directions and all off-diagonal edges xᵢ,yⱼ are red.
* The two chains run in the same blue direction. For i<j one of xᵢ,yⱼ and xⱼ,yᵢ has reverse blue from x to y and the other is red.

Indeed if yᵢ<xⱼ for i<j then xᵢ<yᵢ<xⱼ and yᵢ<xⱼ<yⱼ force both blue chains to increase. The other reverse comparison would force both to decrease instead. Thus it suffices to exclude the possibility that all such matchings have both chains in the same direction and both off-diagonal labels red.

## Coupled labels and intermediate samples

Use the profile and coupling notation of [BlueClique.md](BlueClique.md). Suppose every such matching has the excluded shape. Consider a coupled forward blue label in C(P,Q) absent from F(P,Q). Both ultrafilters must be nonprincipal, since a principal coordinate makes every coupled label equal to the profile entries. Recursively choose the pairs with these ultrafilters. Impose on each new pair all four cross labels from every previous pair dictated by the profiles with previous coordinates sampled first. Also require each new x to belong to the P-large sets on which the prescribed first-sampled labels to P and Q are attained on a large set, and likewise each new y on the Q side. The combined restrictions are a large rectangle, hence attainable with the coupled forward blue label. This gives a disjoint incompatible matching with fixed comparison matrix. Its chain directions are the first-sampled diagonal entries of P and Q, and the two off-diagonal labels read from x to y are the entries of F(P,Q). Consequently extra blue is possible only for equal nonprincipal diagonal types and a profile with both entries red. Taking converses gives the same rule for extra reverse blue.

Here is a necessary condition valid in every representation. Fix P,Q and a demand a,b on the profile entry with P sampled first. Choose a witness z(x,y) to the demand whenever this entry occurs, and define z arbitrarily elsewhere. Let R be its projection when sampling x from P then y from Q. For each ultrafilter D let m(D) be the label from t to z(x,y) when sampling x,t,y from P,D,Q in that order. The following hold simultaneously.

* Either m(D) belongs to C(D,R) or it is identity and D=R.
* The two triangles with t and z and either x or y are legal. The labels x to t and y to t use P first and Q last respectively.
* For every c in C(D,E), the triangle with legs m(D), m(E) on c is legal. Indeed insert a coupled D,E sample between x and y. Its coordinate projections preserve both m values. The witness depends only on x,y.

These conditions include cases where D or E is one of the original ultrafilters. We impose the conditions only for demands on profile entries.

## Choosing the extreme contacts

Call a nonprincipal ultrafilter high if for each fixed point its members almost surely do not precede that point in blue. Define low dually. These have forward and reverse diagonal directions respectively. For any high H and either red sign, there exists a low L with the specified sign in C(H,L). In fact for each actual h choose a low ultrafilter Lₕ concentrated on points of that sign from h. This uses the extreme lemma in the chosen signed red neighbourhood over arbitrary finite tests. Sampling h from H then l from Lₕ gives the required coupling, since each Lₕ is low and avoids every fixed finite set. The dual construction supplies a high contact to any low L.

The first finite check applies to **any** high H and low L with a coupled red sign. Normalize that sign by red reversal to label 0 in the program. Neither entry of F(H,L) can be forward blue by the extreme restrictions. Thus both entries are among 0,1,3. The first check rejects codes 0,1,4,5,7,13,15. Only codes 3 and 12 remain. In particular every such coupled red sign has to occur in the profile and its other entry must be reverse blue.

For code 3 add another low contact L′ to H, this time with the opposite red sign. The preceding result implies F(H,L′) has code 7 or 13 after undoing the sign reversal. For code 12 instead add another high contact H′ to L and apply exactly the same rule to F(H′,L). The second finite check rejects both starts. Each check uses only the stated assumption on extra blue, the general profile rules, and the extreme conditions. The first check does not presuppose the restriction it proves.

## Verification

[PairSamples.lean](PairSamples.lean) proves the separate and joint sampling rules. [SampleMatching.lean](SampleMatching.lean) constructs the array when a coupled label is missing from both sampling orders. [IntermediateSamples.lean](IntermediateSamples.lean) proves the intermediate sampling rule. The Lean predicate `Joint` permits the identity label, so its statement about possible intermediate values includes equality. The following finite verification is outside Lean.

Run the standalone checker with

```sh
g++ -O3 -std=c++17 -march=native matching_shapes.cpp -o /tmp/matching_shapes
/tmp/matching_shapes
```

The frame search and preservation invariant are those of [BlueClique.md](BlueClique.md), with the following changes.

1. The mask extras adds both blue signs to the coupling upper bound on all-red profiles with the same nonprincipal diagonal type at both ends, exactly as allowed by the supposition.
2. In addition to the usual demands left on compulsory and tentative labels, supported checks p on every ordered profile entry sampled first, including diagonal entries. Identity needs no demands in this check. A candidate row and profile for R must provide both requested coupled legs and pass Mid. The initial domains for m use the coupling upper bounds augmented by identity whenever the profile could be diagonal. The table tri intersects these with the two triangle tests. The search solve uses G to impose the last condition on all compulsory labels. Only the upper triangle of the compulsory matrix is needed. By the preceding argument every actual witness projection has such values, so every actual row still survives. The branching step can choose these ordered demands with the same test. Skipping a demand that looks covered can only forgo a possible rejection.
3. In other_contact the new extreme is anchor 2. Its diagonal direction and mixed profile are prescribed as above. Against the old extreme of the same type the new extreme sampled last must pass the high or low restriction. The field extra records which blue label is forbidden from this new anchor when sampled last against each further row. It is zero when no such anchor is used.

The initial profile and branch totals at three, four and five anchors are as follows.

| Profile | Third | Fourth | Fifth |
|---:|---:|---:|---:|
| 0 | 8 | 28 | 50 |
| 1 | 4 | 22 | 16 |
| 4 | 4 | 22 | 16 |
| 5 | 0 | 0 | 0 |
| 7 | 0 | 0 | 0 |
| 13 | 0 | 0 | 0 |
| 15 | 0 | 0 | 0 |
| 3 | 7 | 11 | 6 |
| 12 | 7 | 11 | 6 |

All are rejected. The conclusion is a disjunction. It does not show that both shapes must occur, and leaves unrestricted representability open.
