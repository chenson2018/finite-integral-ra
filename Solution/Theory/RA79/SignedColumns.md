# At least six signed columns at each end

Fix a nonempty representation of 79₈₃. Each end separately needs at least six different signed columns. In fact there cannot even be five chosen high probes such that every ordinary point sees at least one of them with each red sign. The low statement follows by reversing blue. The other end can have any number of columns, including infinitely many.

The direct lower bound of five is also checked in [SignedCover.lean](SignedCover.lean). The stronger conclusion here is separate from Lean. The argument for five uses the standalone finite verifier `signed_columns.cpp`.

## Probe conventions

Use diversity labels 1 and 2 for red arrows and their inverses, and 3 and 4 for blue order and its inverse. Write T(c,b,a) for legality of an ordinary triangle with labels c from x to y, b from y to z and a from x to z. If all are red, T means c=b≠a. If all are blue, T means c≠b or c=a. Otherwise it is automatic. On any distinct points x,y of label c and for any diversity labels b,a with T(c,b,a), there is a third point z with the specified labels.

A probe is a nonprincipal ultrafilter on the base. Its column C_P(x) is the constant label from ordinary x to almost every sample of P. A high probe has C_P(x) in {1,2,3} for every x. A low probe uses {1,2,4}. Both are nonprincipal since diagonal label 0 is forbidden. For any x and red sign d, an arbitrarily low point with that sign from x exists, giving a low probe with that column entry by extending the finite tests to an ultrafilter. Similarly for high. This is where extreme availability is used.

For a finite list of probes the ordinary profile of x consists of its labels to them, in list order. The generic profile G_i is the unique such profile on a large set in the ith probe. In particular infinitely many ordinary points have profile G_i. For every ordinary profile p and every i, an actual edge from p to G_i with label p[i] occurs. Fix an ordinary representative x of p and sample the ith probe after x. For every actual edge p to q of label c we have T(c,q[j],p[j]) for every column j, by sampling that column last. Every generic profile admits a forward blue edge to itself, since there are infinitely many points of this profile and they share a red sign in the first five columns. Consequently G_i[i] is blue. Indeed, if this entry were a red sign d, the required edge from G_i to G_i of label d would violate T at i.

## The direct counting argument

Suppose k signed columns cover both signs at every point. Write U(x),V(x) for the positions of labels 1,2 respectively and S(x) for their union. For x→y we have U(x) disjoint from S(y) and V(y) disjoint from S(x). The only possible overlap of the two supports lies in V(x) and U(y).

Let x,y be distinct with identical U,V. By saturation choose x→z with y blue to z.

* If S(x),S(z) are disjoint, take y→t←z. Then U(x),V(x),U(z),V(z),V(t) are five mutually disjoint nonempty sets.
* Otherwise choose a in V(x) and U(z). Take y→s→z. Then U(x),V(z),{a},U(s),V(s) are five mutually disjoint nonempty sets.

Thus k≥5 since a profile repeats by infinitude. At k=5 the set U(x) is a singleton for any repeated profile, and so is V(x) by flipping red. This holds for every generic profile, including those of low probes and return middles. Ordinary profiles that might occur only once are not assumed to satisfy this conclusion.

## Simultaneous contacts and returns

Fix five high probes as the first five columns. Given a low probe L and one of the high probes H_i, a simultaneous contact of sign d means there is an ultrafilter on actual edges h,l of label d with prescribed marginals H_i and L. This holds whenever G_i[L]=d or G_L[i]=3−d, by sampling the endpoints in the corresponding order. It may also hold otherwise.

For each such contact choose a return h<w<l by the witness rule, and take the marginal W of w. It is nonprincipal. If w were fixed on a large set then h<w on that set would contradict the high property at w. For every ordinary profile x the three entries on H_i,L,W obey the following rules, by testing x against a simultaneous triple.

* If x hits H_i,L in red, the signs are d,3−d respectively.
* If x sees W by label 3 then it hits L in red.
* If x sees W by label 4 then it hits H_i in red.

These are the tests in `opt`. In addition actual edges occur from the generic profiles of H_i to L with label d, from H_i to W with label 3, and from W to L with label 3. This uses only that simultaneous marginals are exactly the chosen probes. Each endpoint having its generic profile is a large event.

## The joint low condition

For each chosen H_i and each red sign d, the following two facts must hold for the **same five-entry low profile q**.

1. Some low probe of generic high profile q sees some ordinary point of profile G_i (first five coordinates) with label d **from that point to the low probe**.
2. A possibly different low probe of generic high profile q gives a simultaneous contact of sign d from H_i.

Indeed, for each ordinary h choose a low probe M_h with C_{M_h}(h)=d. The five-entry generic profile of M_h has a constant value q for H_i-almost every h. On this same large set one may insist on the high profile G_i of h. This proves the first fact using any one such h. For the second take the iterated ultrafilter sampling h from H_i and then l from M_h. Its first marginal is H_i. Its second marginal L is low because each M_h is low on every ordinary test, and its generic high profile is q. The simultaneous edge has sign d by construction. This argument does not require interchanging the two sampling orders.

In the verifier, `allowedLow[p][q]` collects possible signs from profile p to low probes of generic high profile q. The masks `matches[i][q]` collect possible simultaneous signs from H_i to such probes. Their intersection for p=G_i must cover the prescribed d for some q. Using the same q is critical in the final elimination.

## Finite verification

The following describes the checks so that they can be reproduced independently.

1. Enumerate five high generic profiles, each with one 1 and one 2, three entries 3, and 3 on the diagonal. Apply the required generic edges and triangle tests. Quotient by simultaneously permuting rows and columns and by reversing red. There are 26,892 accepted labelled matrices and 131 representatives. List every ordinary high profile using labels 1,2,3, containing both red signs, and satisfying the generic edge constraints.
2. For a fixed generic array use `support` on the ordinary profiles. Start with every possible edge passing all column triangle tests and any previously retained restrictions on shorter profiles. Delete a profile losing any required edge to a generic profile or losing a diversity label altogether. Delete any edge c between p,q lacking an intermediate profile for any legal pair of diversity labels in T. The intermediate profile may agree with either endpoint's profile. Require every generic profile to remain, with a blue self-edge. Iterate to stability. This never deletes actual edges since every saturation request has an actual witness. Checking only forward labels 1 and 3 while deleting inverse edges simultaneously is equivalent.
3. Add one low probe at a time. Its generic profile has two high hits and low self-label 4. Try every vector of labels 1,2,4 from the high generics to it. Apply the six-column generic and ordinary constraints.
4. For every mandatory simultaneous contact from either independent sampling order, require its return. Enumerate the six generic labels to W under the return rules. Decorate ordinary profiles by their possible labels to W, checking the same rules and generic triangles. Apply `support` and require the simultaneous edge from H_i to L. For each contact union the surviving ordinary edge sets projected to six coordinates over all possible choices of W. Intersect these unions for the different mandatory contacts. Repeat until stable or impossible, using the reduced six-coordinate edges on subsequent checks. For each additional prospective contact use its own return to further restrict the edges separately.
5. For each pair i,d, union the surviving projections to the first five columns over low probes allowing that contact. Intersect those unions over all i,d. Also discard any ordinary profile lacking low targets of both signs, and check the joint low condition above. Reapply the ordinary constraints and repeat the whole low-probe test whenever the five-coordinate edge set shrinks. All projections retain every actual edge, as for each actual contact one fixed actual choice of return suffices for all ordinary edges.
6. In the stronger pass also prescribe the seven-entry generic profile of W. Its five high entries hit both signs exactly once and the self-label is blue. Require all three simultaneous edges and use the following additional test, `anchorAC`, on the seven columns. Fix a hypothetical ordinary point x of any candidate profile. Add a coordinate consisting of the label to x, with a special row of label 0 for x itself. An edge to that row must equal the added label, an edge from it the inverse label, and an edge between two other rows must pass the triangle test with x. The generic label at each probe to x is the inverse of x's corresponding coordinate. Enforce generic edges and the same saturation test on this enlarged table. Project surviving edges incident with x to restrict those ordinary edges. This is sound for each actual x. The special row permits x itself to witness requests between two other points. The implementation skips this optional test when its scratch table would be too large.

Build and run with GNU C++17 and libstdc++.

```sh
cd Solution/Theory/RA79
g++ -std=c++17 -O3 -march=native signed_columns.cpp -o /tmp/signed_columns
/tmp/signed_columns
```

For separate jobs, run `/tmp/signed_columns r 4` for r=0,1,2,3. The verifier uses assertions, so leave them enabled. The result column is a ten-bit mask of remaining contacts if any required i,d is missing, −1 for a failed five-coordinate support test, and −2 for the joint low condition. A surviving matrix would have code 1023 and would fail the last assertion.

All four jobs terminated normally in the local verification, with 33, 33, 33 and 32 matrices checked. Only matrices 61, 64, 66, 128 and 130 needed the stronger tests, with final codes 15, 0, 0, −2, 0 respectively. The single-process run gave identical results for every matrix.
