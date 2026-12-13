# At most six unsigned supports at a fixed end

Assume some fixed bound on the number of ordinary points where probes with distinct unsigned supports at this end agree in a given red sign. Write A_i for the unsigned supports. Finiteness follows from [the infinite-family theorem](../../ManyAnchors.lean), since two different supports agreeing on arbitrarily many common anchors would contradict the bound. Every support contains a signed tail by the argument for [incoming](../../ThreeHits.lean), so is infinite. At any point x let T(x) be the set of indices of supports containing x. This set is nonempty. With any finite list of representatives, we may discard a finite exceptional set so no two distinct represented supports have equal red signs at a remaining point. In particular, on choosing one representative of every support, 1 ≤ |T(x)| ≤ 2 outside those exceptions.

For each k fix one representative H_k of A_k. Let T_k be T(x) at a generic sample x of H_k. It is nonempty, has size at most two and omits k by the blue self-label. If A_i is properly contained in A_j, then every T_k containing i contains j too.

We use the signed-tail observation. Whenever x misses A_i and some p in A_i satisfies p<x, one entire sufficiently high signed tail at x lies in A_i. Indeed otherwise take one high neighbour of each sign outside A_i, far enough up their respective signed orders that every later member is high over p. Sample h from H_i, above both neighbours and x, and red to p. Choose h<w<p. The blue square p<x<h<w<p forces w red to x. The chosen neighbour of that same sign is blue to w and below h, hence below w. This contradicts w<p by the choice of the neighbour.

For each k put
```
R_k = {i outside T_k and {k} such that A_i is not contained in A_k}.
```
For i in R_k choose p_i in A_i outside A_k. Take x generic in H_k, in the profile T_k, outside the exceptions and above all p_i. Thus for each i in R_k some signed tail at x lies in A_i. Pick a point of each signed order sufficiently high for all these conditions and outside the exceptions. Their memberships cover R_k, giving |R_k| ≤ 4. When T_k = {a,b}, the fixed representatives H_a and H_b give opposite signs at x. Sampling them after x and sufficiently high in their signed orders gives the stronger condition
```
R_k ⊆ T_a ∪ T_b.
```
Both assertions hold for the same fixed list of representatives.

Take A_0 minimal for inclusion. These bounds give at most seven supports. If there are seven, T_0 must be a pair, say {1,2}, and T_1,T_2 must partition the remaining four indices into pairs, say {3,4} and {5,6}.

Each support has at most one strict superset among the supports. Otherwise infinitely many points hit at least three supports. Write p(i) for the index of the strict superset if present, and −1 if absent. We cannot have two consecutive strict inclusions. Each i from 1 to 6 occurs in one of the three displayed pairs, so p(i), if present, can only be its partner. The function `parents` lists all 135 possibilities for p.

For each p start with the three fixed rows and all one- or two-element possibilities for T_k at the other indices, excluding k itself and enforcing inclusion. Remove any singleton for which |R_k| > 4 and any pair {a,b} for which no remaining rows at a and b cover R_k. An actual collection of rows could not be removed, since its own rows give all these covers. Iterate until no change or a row runs out of possibilities. In every case a row runs out.

Run `python3 -B seven.py` with assertions enabled. It uses only the standard library. The number of parent assignments and number surviving are
```
135 0
```

This argument concerns one end only and requires no assumption on the opposite end.
