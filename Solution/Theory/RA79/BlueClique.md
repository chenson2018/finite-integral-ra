# An infinite clique of incompatible blue edges in every representation

The following computer-assisted proof uses only the triangle and witness rules and the elementary extreme lemma. It works for arbitrary representations and has no stability assumption. Write x<y for forward blue.

**Claim.** There are infinitely many pairs (xᵢ,yᵢ) such that xᵢ<yⱼ holds exactly for i=j. In fact, after thinning we may require all the entries to be distinct, each list to be a chain in one blue direction, and the two off-diagonal labels to depend only on the order of i,j.

## Two ways to compare ultrafilters

Use all ultrafilters P on the base, including the principal ones. For P,Q record a profile F(P,Q) with two entries, each a label from a P point to a Q point.

* At bit 1 take the unique label c such that for P-many x, for Q-many y, L(x,y)=c.
* At bit 0 reverse the order of the two quantifiers, keeping the label read from x to y.

The profile on Q,P reverses the entries and takes converses. The only profile involving identity is constant identity between the same principal ultrafilter. For a nonprincipal P the profile F(P,P) has one of the two blue labels in the first-sampled entry and its converse in the other entry. Indeed a triple sampled successively from P has the same label on each of its three forward pairs. This excludes red.

Independently record a set C(P,Q) of **diversity** labels. A label c belongs if for every A∈P and B∈Q, some x∈A and y∈B have L(x,y)=c. Equivalently there is an ultrafilter on ordered pairs supported on label c, projecting to P and Q. To obtain it, include the prescribed rectangles and the label constraint, then extend by the finite intersection property. Both diversity entries of F belong to C.

Suppose the claim fails. **Every blue label in C(P,Q) then occurs in F(P,Q).** Otherwise, taking converses if needed, there is a coupled forward blue label while the two profile entries are different from forward blue. Choose xᵢ,yᵢ recursively with xᵢ<yᵢ and neither cross edge to any previous pair forward blue. At each choice we require xᵢ to belong to the P-large set of x for which Q-many y fail x<y, and dually for yᵢ. These requirements make all the subsequent cross restrictions large on the respective sides. Thus the choice exists by C. The resulting infinite family contradicts the supposition.

Three exact rules will be used.

1. Every triple of profiles satisfies the triangle rule in all six sampling orders, even if ultrafilters repeat. This follows by successively sampling the three points and intersecting the finitely many large sets. The same argument justifies the diagonal profile observation.
2. For c∈C(P,Q) and any ultrafilter D, put the coupled pair in a triangle with an external D point. Sampling D either before or after the coupled pair gives a legal triangle with c and the two corresponding entries of F(D,P), F(D,Q). Indeed a coupled ultrafilter has the prescribed projections in both cases.
3. If c∈C(P,Q) and the triangle with labels c on x,y and a,b from x,y respectively to z is legal, with a,b diversity labels, there is R with a∈C(P,R), b∈C(Q,R). In the coupled ultrafilter for c, choose an actual witness for each pair and project to the witness coordinate. The other two projections give the desired couplings. This rule applies also to P=Q. It requires no choice of a sampling order for the witness.

## Two starting ultrafilters

Over each finite test take a low l and a high h red to l, and a return h<m<l. Here h high over a test means h precedes no member in blue and l low means no member precedes l in blue. The extreme lemma supplies such samples avoiding the test. Use an ultrafilter on finite tests containing the supersets of every finite set, and project to H,L,M respectively. Then H,L are nonprincipal with forward and reverse blue diagonal orders. When H is sampled last, a profile from H to any other ultrafilter cannot be forward blue. When L is sampled last a profile from L cannot be reverse blue.

Since 3∈C(H,M) and 4∈C(L,M), these labels are in their profiles by the no-clique hypothesis. Hence they occur with M sampled last. Sampling H,L in either order and then M excludes reverse blue in either entry of F(H,L). Forward blue was already impossible by the extreme restrictions. Thus both entries are red. Reverse red globally to make the first-sampled H entry 1. This leaves just two initial profiles.

## Finite check

Run the standalone verifier with

```sh
cd Solution/Theory/RA79
g++ -O3 -std=c++17 blue_clique.cpp -o /tmp/blue_clique
/tmp/blue_clique
```

The code encodes the four diversity labels by 0 through 3, and identity by 4. The low two bits of a profile give its value at bit 0, the next two at bit 1. Profile 16 is constant identity. The diagonal codes are 11,14,16. The initial profile choices are 0 and 1.

In `prepare`, `opt` implements rule 1, `sides` tests a profile against its two diagonals, and `ext` implements rule 2. For a profile f the set `strict[f]` consists of its diversity entries. Its upper bound `poss[f]` adds both red signs, except for constant identity. For a set S of labels, `need[S]` is the union of the legal demands (a,b) on its members. The mask `pack[U][V]` is the Cartesian product of label sets. Thus rule 3 asks that demands be covered by these products over all witness positions.

A frame fixes finitely many anchor positions with profiles F and compulsory sets K⊆C. Initially K consists of the profile entries alone. A candidate row d for one more position records the diagonal type and the profiles from all anchors. It also stores upper bounds u on C from each anchor to d and from d to itself. When adding a row we check rule 2 on all compulsory anchor labels with d as the external position. We intersect the initial upper bounds with the tests of rule 2 using every available external position, including d. The initial rows over H,L also impose the extreme restrictions.

For each row d the routine `supported` tests demands on the compulsory anchor labels, and on all labels in the upper bounds incident with d. For each possible witness row e, enumerate every profile from d to e passing rule 1 against the diagonals and each anchor. Compute the upper bounds to e using d as an additional external position, and on d,e using all available external positions. Remove from the outstanding demands every pair in these products. A remaining demand on a compulsory label rules out d. On a pair incident with d it removes each label needing that demand from the upper bound. Loss of a profile entry rules out d. Repeat until the rows and their upper bounds stabilize.

For any actual assignment of the anchors respecting the compulsory labels, every actual position retains its row and every C set remains contained in its upper bound. This holds initially by rules 1 and 2. It is preserved by pruning since a demand on an actual label has a witness by rule 3. That witness has a surviving row by induction, and its profile with d passes all the necessary tests. Several actual positions may share one row. The tests allow a witness to use the same row as d and consider all possible profiles in that case too.

Finally select a compulsory demand and try every surviving candidate witness row. In each branch promote it to an anchor, add the two requested labels as compulsory, and extend all previous rows by every compatible profile from this new anchor. Recomputing upper bounds from scratch here is safe. The actual witness guaranteed by rule 3 occurs in one branch, which preserves the same invariant. Skipping demands that appear already covered by the anchors is only a search heuristic. The verifier reports failure if no demand is selected or the depth limit is reached without a contradiction.

For profile 0 there are 76 rows after pruning, six branches at the third anchor, 26 at the fourth and four at the fifth. For profile 1 there are 61 rows, four branches at the third anchor, ten at the fourth and three at the fifth. All branches fail and the verifier ends with `Both mixed profiles rejected`.

This proves the claimed infinite family. Its rows and columns are individually injective by the missing cross comparisons. Each pair can therefore share a point with at most two others, so pass to disjoint pairs. Infinite Ramsey on the four labels between pairs gives the remaining assertions by the triangle rule.
