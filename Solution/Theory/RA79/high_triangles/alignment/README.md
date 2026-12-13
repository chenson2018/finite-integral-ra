# Some ordered comparison across the two ends is red

Fix the forward blue direction <. Write [X,Y] for ordered comparisons sampled first in X and then in Y. Say that X hits Y when this comparison is red. Say that two probes are jointly red if there is a coupling on red pairs with those marginals. The signs of the red arrows are +1 and −1. This note uses +2 for < and −2 for >.

**Conclusion.** In a nonempty representation, there are a high probe and a low probe for which at least one of the two ordered comparisons is red. We first derive a forced alignment under the contrary hypothesis and then contradict a single required witness.

First suppose no high probe hits a low probe. Then the jointly red graph at the high end is complete tripartite, every joint red edge occurs in both ordered comparisons, and the signs are oriented cyclically on the three parts. If also no low probe hits a high probe then the colours can be named consistently at both ends. In that case, for some finite F, the union of the high and low regions over F has a three-colouring in which every ordinary red arrow goes forward by one modulo three. This statement makes no assertion of completeness for actual pairs of ordinary points.

The checker uses Python 3 and the standard library. Run `python3 -B aligned.py` and then `python3 -B witness.py` in this directory. The expected output gives the number of clauses and additional clauses verified by unit propagation under their negations.

    twins 9687 25
    align 26553 9
    cross 39175 1

## Returns and comparisons

For a high H and sign s choose a low companion L by drawing an ordinary h from H and then sampling a low probe supported on its s-neighbours. A low probe of this kind exists at each h by the extreme-neighbour lemma. Choose a return h < w < l, writing W for its middle marginal. The dual construction starts with a low probe and chooses a high companion. We also use a return on any given jointly red high and low pair.

The ordered comparison table consists of diversity labels with no reverse blue entry toward a high probe or forward blue entry toward a low probe. The diagonal is blue. For the table entries enforce all legal triangles on ordered samples. In addition, given any joint pair with known sign, sample a further probe entirely before or entirely after that pair to obtain two more triangle tests. Apply these tests to the endpoint pair and each blue side of every return.

For any such W a red mark [X,W] = r implies that each high target Y with [X,Y] = r has [Y,W] = −2, and each low target Z with [X,Z] = r has [Z,W] = +2. This is the return-sign rule. It also holds for the high or low companion of sign r drawn conditionally after X: for a generic ordinary x the entire corresponding signed tail is on the required side of W. This applies to all the previously chosen companions even when the return used is their own. These are exactly the additional conditions in `children`.

## One direction with no hits

Let H have no ordered hit at any low probe. At W for its low companion L of sign s the mark [H,W] is −s. Mark −2 would require a diagonal hit [H,H], and +2 would require [H,L] red. Mark s would force [L,W] = +2 by the conditional return-sign rule, hence [L,L] red, again impossible.

If H and J both have no ordered hits at any low probe and are jointly red of sign d from H, take the return at H of sign −d. The mark at H is d, so J has no red mark by cyclicity. Mark +2 would give a hit at this low companion. Thus J has mark −2 and hits H. Reverse their roles for the converse hit. In particular there are no loops.

If H and J have no such joint contact, the first test proves that J also has mark −s at each return of H constructed as above. Use indices 0,1 for H,J, low companions 2,4 of H and 6,8 of J at signs +1,−1 respectively, and the next index after each low companion for the middle. The test excludes mark +1 at J for the first return at H. Neither blue mark is possible by the assumed misses. Red reversal supplies the other case.

Consequently any high probe hit by J hits H, by applying the return-sign rule to the appropriate mark at J. Assume now that **no high probe hits any low probe**. Then hits between high probes are symmetric. Any two nonadjacent high probes have the same neighbours, so nonadjacency is an equivalence relation. For any three different classes all ordered comparisons between representatives are red. Ordered triangles force a cyclic orientation and converse signs. A fourth class is impossible, since two of the three signs from one representative would coincide. There are three classes by the pairwise contact theorem (`Pentagon.threeContacts`), which suffices even though the three couplings need not be simultaneous. The signs are uniform across classes as we vary one representative while keeping representatives of the two other classes fixed. Any joint pair also has the resulting sign, by sampling a representative of the third class after that pair.

## Aligning the two directions

Impose also the absence of ordered hits from low to high. The preceding result applies to both ends. Number the classes at each end cyclically, initially without matching the names. These classes are clopen on the respective spaces of probes. Indeed class membership is noncontact with a fixed probe in that class, hence tested by membership of a fixed ordinary support in the ultrafilter. Thus one can also give ordinary samples colours which are generically correct for every probe at the indicated end.

At any ordinary point, all high targets of one fixed sign must have the same colour by cyclicity, and likewise for low targets. The two colours at signs + and − are either equal or the latter is the cyclic successor of the former. This is again cyclicity, now applied when the two target classes differ. The same restriction holds between the two conditional companions of a probe, since each companion colour is the eventual target colour at the first ordinary sample. This uses the clopen test and does not require that the two conditional choices be independent.

Use high roots 0,1 with [0,1] = +1 and the same four low companions as before. Also use high companions 10,12 at signs +1,−1 drawn after low 2, with middles 11,13. The second test enforces the preceding colour rules and the absence of hits in both directions between opposite ends. It excludes failure of the conjunction

    [2,4] = +1,  [2,6] = +1,  [2,8] = −1,  [0,10] = −1,  [0,12] = +2.

In particular, when a high probe of colour i varies, the low colour chosen at sign + depends only on i: keep a common high representative of colour i+1 for index 1 and its low companion 6. The low colour of 2 must be the predecessor of that of 6. Thus the map on colours commutes with cyclic successor. Name the low classes so that the positive companion of high i has colour i+1. The negative companion then has colour i−1. The analogous map from low to high is also constant on classes. Applying the last two comparisons above to one chosen probe 2 in each low class shows that the positive and negative companions of low j have high colours j+1 and j−1 respectively.

Finally take any joint red pair of sign +1 from high 0 to an arbitrary low probe 14. Add a middle 15. The third test uses the same hypotheses as the second and the three new joint pairs. It does not assume that 14 is drawn conditionally after 0. It excludes any red mark [2,14]. Thus the low endpoint has the colour of 2, the successor of the high colour. Reversing red and reversing the cyclic names together proves the corresponding negative statement.

The conclusion on ordinary regions follows by compactness. Colour ordinary samples by the class tests above, choosing the two test regions disjoint by any finite obstruction to containment in a single red neighbourhood. If every enlarged finite test admitted a wrongly coloured edge, taking limits would give a jointly red pair of high or low probes of the wrong colours or sign. The same argument shows that eventually at every ordinary point of colour i on either end, both high and low targets of sign s have colour i+s: a counterexample on arbitrarily late tests supplies a conditional companion contradicting the alignment.

## A required witness rules out the alignment

Continue to suppose that there is no ordered hit in either direction between the two ends. Fix a high H of colour 0 and a low companion L of sign +1 drawn after H. The latter has colour 1. Include a return with middle W.

Take an ordinary low sample a of colour 0 and then an ordinary high sample b of colour 1, chosen so that a < b. This last comparison is possible because the ordered comparison from low to high is blue. We also impose the following finitely many generic conditions. Write the signature of a point for the colours of its high positive, high negative, low positive and low negative targets, in that order. These colours are well defined at every ordinary point by the same-sign rule. The signatures of a and b are given by alignment, and their values on the fixed H and L are the corresponding ordered entries.

| point | signature | label to H | label to L |
|---|---|---|---|
| a | (1,2,1,2) | +2 | +1 |
| b | (2,0,2,0) | −1 | −2 |

These conditions are compatible. One first selects a with its listed properties such that a generic sample b satisfies a < b, then b with all its listed properties. There is no simultaneous sampling demand involving the fixed columns H and L.

The blue pair a < b requires an ordinary z with a → z → b in red. Since b sees z and H with the same red sign, z misses H. Since a sees z and L with the same red sign, z misses L. Thus the labels of z to H and L are respectively +2 and −2. At either end the two target colours of z are equal or the second is the cyclic successor of the first. Hence just 36 signatures are possible.

The checker `witness.py` uses the same return tests as `aligned.py`. In each case one can add arbitrary signed targets of the three ordinary points and then take conditional companions at either sign. The lookup table chooses a small sufficient collection. Root number 4i+j denotes a probe witnessing entry j of the signature of ordinary point i, with a,z,b numbered 0,1,2 and the four signature positions numbered from zero. A pair (k,d) in the second list adds a companion of sign d to root k, with a middle for that return. Its colour is the colour of root k plus d modulo three. The extra probes need not be distinct.

Use variables for each ordered comparison of two probes and for each label from a,z,b to a probe. Impose the known comparisons of endpoint probes, the required colours for any red label from an ordinary point to an endpoint probe, and the prescribed entries on H, L and the selected roots. Check triangles through two ordinary points and one probe as well as triangles on ordered samples. For joint pairs of a return an ordinary point is always sampled first. Apply the return-sign rule also at each ordinary point. These are necessary conditions even for probes chosen after z.

All 36 cases give a contradiction by unit propagation alone. The expected final output is `36 205438`, giving the numbers of cases and clauses. This contradicts the existence of the required red middle z and proves the conclusion.
