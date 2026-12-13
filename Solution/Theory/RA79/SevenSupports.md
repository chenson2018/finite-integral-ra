# Seven neighbourhoods in an oriented graph of diameter two

Let G be an infinite oriented graph. This means that there are no loops and each pair of distinct vertices has at most one arc in either direction in total. Assume that every triangle of arcs is cyclic and every ordered pair of distinct vertices is joined by a directed path of at most two steps.

**Finite test.** There is a finite set F of vertices such that for any seven vertices outside F, some member of F is adjacent to at most two of the seven. Both arc directions count as adjacency. The seven vertices may repeat, and hits are counted by position.

The red graph of a representation of 79₈₃, keeping directions, satisfies these hypotheses. A red arrow has a two-step path back by cyclic completion. A pair with no red edge has a red two-step path in either direction. The proof uses only these red paths and the triangle prohibition.

## Application to the two ends

In particular, if neither end admits a fixed common neighbour for the alternating chain, the graph of all simultaneous mixed contacts has matching number at most six. Otherwise choose seven disjoint contacts and a middle probe for each return. These probes are nonprincipal, since a fixed ordinary point cannot lie above arbitrarily high samples testing that point. Each ordinary point meets at most two high and at most two low endpoints. The covers by two endpoints and the middle force at least three middle hits, a contradiction.

## Equivalent formulation with columns

Label ordered pairs of distinct vertices by 1 for an arc, 2 for a reversed arc and 0 for no edge. A column assigns one label to every vertex. Require that for every finite test E there is a vertex outside E giving exactly the specified labels from all vertices of E. A nonprincipal ultrafilter gives such a column by taking the eventual label from each vertex.

The equivalent conclusion is that for any seven such columns, some vertex has at most two nonzero entries. The finite test implies this by realizing the seven columns on F. Conversely, if no test works, choose a counterexample tuple outside each finite E. Take an ultrafilter on finite subsets containing all enlargements of each prescribed finite set, which exists by the ultrafilter lemma. At each coordinate and vertex take the label on a large set of tests containing that vertex. This defines seven columns satisfying the requirement by intersecting finitely many large sets. Each vertex has at least three nonzero entries, contradicting the column conclusion.

## Bounds used by the checker

Suppose every vertex has at least three nonzero entries, called hits. A profile is its seven labels. A column cannot hit three points on a directed two-step path. A realization of that column outside the three points would force opposite orientations at the middle point by the two cyclic triangles.

Every point x has a non-neighbour. Otherwise its outgoing and incoming neighbours form two independent sets. Every arc between them would have to go from the outgoing to the incoming set by cyclicity. Two vertices in either set could not be linked by a directed two-step path. Thus there would be at most three vertices. Take a non-neighbour y of x and paths x→p→y and y→q→x. These four distinct points receive at most two hits from each column. Consequently x has at most 14−9=5 hits. This leaves 1,512 possible profiles.

For each column j choose a generic profile G_j, so that every finite test has a realization of column j outside that test with profile G_j. Such a profile exists because otherwise one countertest per profile would give a contradiction on taking their finite union. A generic profile therefore occurs infinitely often. Two distinct occurrences are nonadjacent since they have a common signed hit. A directed two-step path between them has its middle point outside every column that they hit. Indeed membership of the middle point in one such column would force two opposite labels there by cyclicity. At least three positions must remain for the middle point, so a generic profile has at most four hits.

For any occurring profile p there is a pair from p to G_j bearing the label p[j]. Realize column j after testing one vertex of profile p. A pair from p to q of label c requires the triple (c,q[k],p[k]) to be permitted for every k, by realizing k after testing the two endpoints. For three nonzero entries the first two must agree and the third differ. Applying this test to p=G_j and k=j proves that G_j[j]=0. Distinct vertices can have the same profile, and generic profiles can repeat.

## Computation

Use GNU C++17 with libstdc++ and leave assertions enabled.

    g++ -Wall -Wextra -O3 -std=c++17 seven_supports.cpp -o /tmp/seven_supports
    /tmp/seven_supports

The output is

    1 9 335 8580 35454 68485 133526 177072
    3807 66 0

The implementation adapts the seven-probe checker to directed paths. The first line counts generic matrix prefixes. At each depth the allowed next generic profiles have blue diagonal (label zero) and three or four hits. Each must admit the mandatory pairs in both sampling orders with all previous generic rows. The symmetry reduction orders the new row on unused positions with identical preceding columns. Permuting such positions preserves earlier rows and permits this sorting.

The initial masks contain every pair permitted by the column triangles. At each prefix, partial removes profiles missing a required pair to a selected generic profile or lacking a required directed two-step path for such a pair. The path tests intersect the appropriate forward and reverse masks over the surviving profiles. A nonedge requires both paths. An arc requires the reverse path. No common predecessor, common successor or mixed witness is requested.

On completing the generic matrix, Table::close applies these tests to all remaining pairs, deleting failures together with their converses. It drops profiles losing required pairs to generic rows, and rejects the matrix on loss of a generic row. Inductively every realized pair survives because every required path has an actual witness. This first stage leaves 3,807 matrices.

Table::anchor fixes a vertex of profile u. Index zero represents this vertex. Every other index is an ordinary profile p decorated by the label a from the fixed vertex, provided that the current table permits this pair. The generic profiles are now (G_j,u[j]), by including the fixed vertex in the test. The initial pairs satisfy their old constraints and their triangles with the fixed vertex. Pairs involving the fixed vertex have exactly their prescribed labels. Apply closure again, requiring also that the fixed vertex and the contact of every other index with it survive. The fixed vertex can serve as a witness. If this fails then u cannot occur. Otherwise for each pair from u of label a to a profile p require that the decoration (p,a) survived. Remove unsupported pairs and their converses. This projection preserves all realized pairs because the actual first endpoint can be the chosen fixed vertex.

Apply this procedure first to the seven required generic profiles, in order. This leaves 66 matrices. For each remaining matrix make one pass through all remaining possible profiles as fixed vertices, deleting any that fail, then apply ordinary closure again. No matrices remain. The computation is separate from Lean.
