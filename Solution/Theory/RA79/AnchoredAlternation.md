# Anchored signed alternation separately at either end

The standalone check `anchored_six.py` excludes the six-high-column case of the one-sided hypothesis. Together with `SignedColumns.md` this proves that the high end alone exhibits the prescribed signed alternation inside a signed neighbourhood. Blue reversal gives the low end as well. No bound on the other end is used.

## Exact statement and verification status

For either blue direction b there is a point z, a red sign a and two distinct labels c,d, all fixed before the following tests. For every finite F there is an infinite blue chain in direction b, all its points extreme in direction b over F. Its labels from z alternate c,d. For every finite prefix of the chain there is a point p receiving label a from all members of the prefix. The anchor p can depend on the prefix. The labels c,d can both be red.

See `AnchoredAlternation` in [AnchoredAlternation.lean](AnchoredAlternation.lean). The implication from a collision at a later probe and the upper bound of six in its absence are checked there. The two remaining computations are separate from Lean. Run [the five-column check](SignedColumns.md) first, then `python3 Solution/Theory/RA79/anchored_six.py` from the repository root.

## Reduction to pairs

Use the probe and return notation of `SignedColumns.md`. Suppose high alternation in a signed neighbourhood fails. For every ordinary x there is a unique signed high column with each red sign at x. Otherwise two columns with a common red sign at x could be interleaved on a blue chain, testing an ordinary point separating them. More generally, for any fixed probe W, at most one distinct high column can have a representative P with P.L W equal to a specified red sign, where P is sampled first. For the same interleaving choose the chain members so each has the specified label to almost all W samples. For each finite prefix choose one W sample after those chain members. This applies to high and low probes and to return middles. The common sign forces blue between the two high probes in either sampling order, since a red edge together with two equal red signs to a later W would form a forbidden triangle. Each new chain member can be chosen extreme over the prescribed F and satisfying all earlier blue comparisons. The two alternating labels are the two column entries at a fixed point z distinguishing the columns.

For any simultaneous mixed return h < w < l, every chosen high representative must hit one of the three resulting columns in red. Otherwise the comparisons l<x<h<w<l, or the elementary return tests at x, are impossible. Each column admits at most two red hits from distinct high representatives. This gives at most six signed high columns. By `SignedColumns.md` there are exactly six.

Choose one representative H_i for each high column. Its generic high profile has one target of each sign by the uniqueness for ordinary points. Each high column has precisely one high predecessor of each sign by counting. For any low probe L, a simultaneous mixed contact exists because its generic high profile supplies two high targets. In any mixed return with H_i and L, the three sets of high predecessors of H_i,L,W partition the six indices into pairs, with one sign of each kind in each pair.

Write P_i for the predecessors of H_i, Q for the predecessors of L. For p in P_i the contact to W must be reverse blue, for q in Q forward blue. Thus H_p.L H_q is red. Otherwise sampling p,q,W in that order gives p<q<W<p. Each p in P_i therefore has precisely Q as its two high targets, so i belongs to Q. In particular Q depends only on i for every low probe incident with i. Conversely every index in Q is incident with that same low probe by sampling the high representative first. The two generic high targets of L are therefore exactly Q, with signs possibly different from those dictated by sampling L second.

Each H_i has some simultaneous mixed contact by choosing arbitrarily low partners at its high samples, retaining the high marginal. Thus the Q pairs cover the six indices, and overlapping pairs agree by the preceding paragraph. Moreover all p in P_i target exactly the pair containing i. This proves that every high generic row targets a pair and each pair is targeted by two rows. Every low probe has one of the three pairs as generic high targets, and every pair occurs.

## The finite check

Number the pairs (0,1),(2,3),(4,5). A high generic row targets a pair other than its own, since its diagonal is blue. Each pair receives two rows. If the two members of a pair have the same target pair, both remaining pairs must also be unsplit and the assignment is a 3-cycle. Otherwise all pairs split. Renumbering pairs and swapping within each pair give precisely the destination lists [1,1,2,2,0,0] and [1,2,0,2,0,1]. At each destination the two incoming rows have opposite orders of the red signs. These are the eight choices in `diagonals` for each list.

In each array list every ordinary profile of six high labels, with exactly one 1, one 2 and four 3s, satisfying the generic edge tests. For each pair t, try a low probe L whose generic row targets t, and whose red predecessors are t. There are four assignments of the two sign orders in these two vectors. The low self-label is 4. As usual, a profile p must admit a label p[j] to generic profile j, which requires T(p[j],G_j[k],p[k]) at every coordinate k.

Decorate the profiles with one low label. For each h in t take each contact sign d from H_h to L supplied by either order, and choose a simultaneous return H_h < W < L. At the six high generic rows the labels to W are forced except for the order of two red signs. Try either order and any label at the low generic row. Check the generic edge constraints on all eight labels. For each ordinary or generic row x require the following three tests.

* If x precedes W in blue, x is red to L.
* If W precedes x in blue, x is red to H_h.
* The triangle on x,H_h,L has labels T(x[h],d,x[6]) in this order. For example, if H_h → L and x is red to both, then x → H_h and L → x.

For **each fixed choice** of the return labels on the seven generic rows, form all ordinary rows of length eight passing these tests. Start with all edges satisfying the triangle rule in every column and whose projections onto the first seven entries have passed earlier tests for this low assignment. The function `prune` deletes a row if it loses any of its required edges to the seven generic rows. It deletes an edge if a legal request over that edge has no witness in the table. Iterate these deletions until nothing changes. If any generic row disappears the choice is impossible. The eighth column tests triangles, without assuming a generic row for W.

Every actual edge survives this procedure for the actual choices. Its endpoints see the required generic rows by sampling after the endpoints, and its witnesses have rows in the very same table. Project away W and take the union over choices for that return. Use the resulting table as a restriction for the next required contact sign. After all contacts, take the union over low assignments in group t. This gives a table F_t retaining every actual edge decorated by its labels to any one low probe in group t.

Project to ordinary high profiles. Each edge must lift into each F_t because every group occurs. Also each endpoint must be able to request a low probe of either red sign, so for each endpoint and sign some F_t must admit a lift with that sign at that endpoint. The latter condition permits a different low probe each time. These are the restrictions in `ordinary`.

## Retaining one ordinary point

For each surviving first profile p, fix an ordinary point u with that profile. In `anchor` add to each row x the label **from u to x**. The only row with extra label zero is p with that extra label, representing u itself. For each of the six generic profiles the extra label is the corresponding entry of p. Check the old edge restrictions and the triangle through u, including the cases when u is an endpoint. Run `prune` on this new table. Retain only the projections of edges starting at u, then combine these over p and require the converse edge too. This keeps every actual edge, by using its first endpoint for u. In particular the point u itself can serve as a witness for a request between two other points.

Running `python3 anchored_six.py` gives the following edge counts before and after each pass.

    Counter({(0,): 8, (756, 708, 0): 8})

The eight split arrays fail before fixing an ordinary point. Two passes remove all edges for each of the other eight arrays. An actual representation has diversity edges, so none of the arrays can occur.
