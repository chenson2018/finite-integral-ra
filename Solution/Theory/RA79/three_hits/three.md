# Three high probes suffice

At either end of any representation, **three high probes hit every high support**, with the hitting sample taken first. Equivalently there are three high ultrafilters such that every high support belongs to at least one of the three ultrafilters.

We use the four-support result of proof.md and its return-sign observation. The additional finite check here is independent of the size of the family. Run `python3 -B three.py` with standard Python 3. No external solver is needed. The expected lines give the pattern, number of clauses and number of auxiliary clauses checked by reverse unit propagation.

    monochromatic triangle 1566 0
    mixed triangle 11787 19
    four-cycle 29645 59
    path 20573 41

## Minimal obstruction and signed tails

If three probes do not suffice, compactness gives a finite family of supports with no such cover. Indeed the high ultrafilters form a closed subset of the Stone space by their finite test conditions, and for a fixed support the condition that one of three ultrafilters contain it is clopen. Choose a family of minimum cardinality and index it by V. Its members H_i are incomparable by inclusion, since the larger of two comparable supports could be deleted. Every high support has an incoming high hitter. Hence the four-support result implies |V| ≥ 5.

Fix high representatives G_i for the H_i. For each high probe Q let R(Q) be the subset of V it hits, and abbreviate R(G_i) to R_i. Place an arrow i→j of sign d when [G_i,G_j]=d is red. Thus the out-neighbourhood of i is R_i, and there are no loops.

For signs d=1,2 define D_i^d to be the set of k outside R_i and distinct from i such that, for a generic ordinary sample x of G_i, a final segment of its signed d-neighbourhood belongs to H_k. At any such x every high Q with C_Q(x)=d has k in R(Q), by comparison to a fixed sufficiently late d-neighbour. Conversely if there is no such final segment, take a high probe on d-neighbours outside H_k. This is possible because the final segments of a fixed signed neighbourhood pass all finite high tests. Different points x may require different probes.

We have

    {i} ∪ R_i ∪ D_i^1 ∪ D_i^2 = V.

Indeed for k distinct from i and outside R_i take p in H_k outside H_i. A generic x of G_i misses H_k and lies above p. The return-sign rule gives one of the two signed tails at x in H_k. The ultrafilter selects a generic sign. There is no assumption that the two D sets are disjoint.

Choose x generically for all the finitely many required assertions at i. For each d choose a high probe in the d-neighbourhood of x and let U_i^d be its row on V. These are actual hitting rows satisfying

    D_i^d ⊆ U_i^d,     i ∉ U_i^d.

In fact if either choice hit i then R_i and the two chosen rows would cover V. This reasoning works for every such x and every choice of the two high neighbours. Thus if i→j has sign d, G_j is an available choice for that sign, and

    D_i^d ⊆ R_j,     i ∉ R_j.

In particular there are no two-cycles. Also each R_i is nonempty, since otherwise the two chosen rows and any hitter of H_i cover V.

## Two consequences of a coordinated return

Suppose i→j has sign d. If k is outside R_i and R_j and a high row hits k without hitting either i or j, then

    k ∈ D_j^d.

Indeed choose an ordinary p in H_k outside H_i and H_j using that row. This also ensures k differs from i,j. Take the return from H_k to p. Both G_i and G_j are above p and miss H_k. By cyclicity the middle sign at G_j is d, because the ordered edge from G_i to G_j has sign d. This forces the asserted whole signed tail by the return-sign rule.

A further consequence is

    i ∈ D_j^(3−d).

To prove it, take a generic x of G_j as above and any high Q in its signed (3−d)-neighbourhood. Its row misses j and contains D_j^(3−d). Suppose it misses i as well. Applying the preceding consequence with row R(Q) to every k in D_j^(3−d) outside R_i and R_j gives

    D_j^(3−d) ⊆ R_i ∪ R_j ∪ D_j^d.

Since j belongs to R_i, the three actual rows R_i, R_j, U_j^d would cover V. Thus every such Q hits i. The final segment criterion and the absence of two-cycles give the conclusion.

In particular, whenever i→j and j→k have opposite signs, k→i must be an arrow. Indeed i is in the signed tail set at j corresponding to j→k, so it belongs to R_k.

## Four finite tests

For any list of distinct indices called roots, the function `rules` uses Boolean variables `hit(u,k)` for k in a row u, `arrow(i,j,d)` for a signed edge, and `tail(i,k,d)` for k in D_i^d. A row u is either an index i itself for R_i, or a pair (i,d) for U_i^d. The functions P and N denote the two actual rows U_i^1 and U_i^2.

The first group of clauses excludes the diagonal hits. For each ordered pair of different indices the second group encodes signed arrows, excludes two-cycles, covers every missed position by a signed tail, and imposes the second coordinated-return consequence and the definition and inclusion for D. For each ordered triple of different indices the last group imposes D_i^d ⊆ R_j for i→j of sign d, the cyclicity of an all-red triangle on three ordered samples, and the first coordinated-return consequence for every recorded row.

For a selected triple of rows we also require a missed position. The program allows each root as that position, or a new index k. In the latter case it tests the same rules on all roots together with k and ensures the triple misses k. The variables for the roots and their chosen rows remain unchanged. Different triples use separate new indices without any comparison to each other, so they can be witnessed by the same index in V. If a triple already misses a root, all the requirements involving its optional new index can be switched off. The small lists of triples in the program are sufficient. Each of their requirements follows from the failure of a three-row cover.

Clauses are numbered using positive integers for Boolean variables and negative integers for negations. To check a proposed additional clause, assume the negation of every literal in it. Start with all unit clauses and propagate a literal when the others in a clause are false. A conflict proves that the additional clause follows, and it can then be used in later checks. The program checks every auxiliary clause this way and finally verifies a conflict with no extra assumptions. The helper clauses were found with a SAT solver. Their derivation by that solver is unnecessary for verification.

The four tests rule out the following patterns, without assumptions on other edges.

1. A directed triangle with all signs 1.
2. A directed triangle 0→1→2→0 with signs 1,2,1 and a fourth vertex 3 missed by 2.
3. A directed four-cycle with all signs 1 in the presence of any fifth vertex.
4. A directed path with all signs 1 through five distinct vertices.

## Conclusion

A monochromatic triangle is impossible by the first test and red reversal. Any other directed triangle can be labelled as in the second test by rotation and possibly red reversal. Then vertex 2 hits every vertex outside the triangle. The three triangle rows therefore cover V, impossible.

Every vertex has a successor, so finiteness gives a directed cycle. Its length is at least four. A change of sign anywhere on it would produce a directed triangle by the second coordinated-return consequence. Hence all signs agree, and we can take them to be 1. A cycle of length four contradicts the third test since |V| ≥ 5. A longer cycle contradicts the fourth. This finishes the proof.
