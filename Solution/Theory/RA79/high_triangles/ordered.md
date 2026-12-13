# A joint triangle forces a compatible triangle or an ordered cycle

At either blue end write X→Y for an ordered red entry of either sign, sampling the high probe X first and Y second. Write X∼Y for the existence of a joint ultrafilter on red pairs with marginals X and Y. An arrow implies ∼, and ∼ is symmetric.

Suppose three high probes have ∼ on every pair. The three witnessing joint ultrafilters need not be compatible. Then at least one of the following holds, possibly on different probes.

* There is one joint ultrafilter on three pairwise red points with all marginals high. Equivalently a directed red triangle occurs among points high over each finite test.
* There is a directed 3-cycle of ordered red entries on high probes.

Assume the first alternative fails. Then for any X∼Y no high probe K can hit both X and Y, and none can be hit by both. In the first case sample K, then the jointly red pair X,Y. In the second case sample the pair and then K. Either order gives a single compatible triple. This is the only way we combine the given joint contacts.

Assume the second alternative fails as well. Choose A,B,C hitting all high supports, by the three-hitter theorem. On the three probes of the given ∼ triangle, each hitter can hit at most one and so hits exactly one. In particular the hitters are distinct. Within A,B,C every vertex is hit by one of the other two since a diagonal entry is blue. Thus there is a two-cycle, since a three-cycle is excluded. Rename the hitters so A→B, B→A and A→C. Rename the given ∼ triangle X,Y,Z so A→X, B→Y and C→Z. These two triples may overlap.

Use two extra probes for each i in Y,B,C. For each ordinary point x and each red sign d choose a high probe P(x,d) seeing the sign d from x. Sample x from i and then a point y from P(x,d). Its marginal Q(i,d) is high and satisfies i∼Q(i,d). The six extra probes, together with the original six, form our list. No distinctness of the twelve entries is needed.

Suppose i misses column j but some hitter k hits j and misses i. Then there exists an ordinary point in the support of j outside the support of i. By the signed-tail lemma, for generic x in i a whole signed tail at x lies in the support of j. Choose the generic sign d. Thus Q(i,d) hits j and every ordered target t of i of sign d hits j. This argument applies to every j in the list, including the six extras. The choices of P(x,d) were made first and are high probes, so their samples can pass subsequent tests and reach the needed tails.

The direct certificate checker uses Python 3 with the standard library. Run `python3 -B ordered.py`. The expected output is `5691 39` giving the numbers of clauses and checked proof hints. In `problem`, `hit` denotes a directed red entry, `sign` is its arbitrary Boolean sign, and `separate` forbids a common hitter or a common target. Impose separation at all required ∼ pairs and all red entries. Exclude directed 3-cycles. The last loop imposes the signed-tail implication just proved, with the two signs coded 0 and 1. A conflict by unit propagation under the negation of each hint verifies it before addition, and a final conflict without extra assumptions proves impossibility.
