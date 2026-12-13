# Three times the point multiplicity

Fix one end of a representation. Write A_i for the distinct unsigned high supports. Suppose that outside a finite set each ordinary point belongs to at most d of these supports. Then there are at most **3d distinct high supports**. In particular, if outside finite exceptions at most r supports can share any one red sign at any point, the bound is 6r. Here d ≥ 1 since every point has both signs available on high probes. The argument requires no restriction at the other end.

In fact assume only that for every high probe at most d distinct supports are hit by its generic sample. The ordinary bound off finite implies this hypothesis by taking any d+1 generic hits simultaneously. This weaker hypothesis still implies that every finite list of supports containing a given support A_j has size at most d. Indeed pick two distinct p,q in A_j, a block. Choose x above p in a red direction missing from q into A_j, by a mixed witness. Then x is outside A_j. The ordinary signed-tail lemma gives a high signed tail at x in A_j. A high probe on this tail exists by the finite test property, and its generic sample hits all the listed supersets of A_j. This reasoning only needs the standard fact that A_j is infinite, which follows from its return partition.

Take any finite sublist and a minimal member A_g under true inclusion in that list. Choose a high representative of g. For each other i in the list take p_i in A_i outside A_g. Choose a generic sample x above these finitely many p_i, hitting at most d supports in the sublist. It misses g by blue self-comparison. Every other i not containing x must contain an entire sufficiently late signed tail at x, by the ordinary signed-tail lemma. Thus x and two sufficiently late neighbours of opposite signs meet the entire list except possibly g. Use a high probe for each sign at x to ensure the neighbours each hit at most d supports in the sublist. This gives at most 3d+1 members and establishes finiteness.

## Structure at equality

Suppose there are 3d+1. Use the whole list V. A representative is any high probe giving the indicated support. Its row is the set of indices hit by its generic ordinary sample, that is, indices i whose A_i contain that sample generically. Fix one representative per minimal index g, writing T_g for its row. We will also use all other representatives when needed.

For each minimal g the same argument yields a partition of V into

    {g}, A=T_g, B, C

with the last three parts of size d. Indeed exactly d indices contain x, exactly d others require the positive tail and d require the negative tail. No overlap is possible. Hence a generic sample of any high probe on a signed neighbourhood of x has membership set exactly B or C according to sign. We choose x with its fixed membership T_g, as well as the conditions above.

It follows that **the set of all rows of all representatives of indices in A is precisely {B,C}**. Each such representative has a red sign at x, and its samples are arbitrarily late in that signed neighbourhood, since they may test every fixed neighbour. Conversely each sign at x is realized by some high representative, necessarily of an index in A. No sign is assumed constant across representatives of the same support.

Write W_j for the set of indices i with A_j ⊆ A_i, including j itself. Every W_j has size at most d by the high probe argument above. For each minimal j other than g, its entire W_j lies in the same part as j, since each part A,B,C is an actual membership set. Each of A,B,C contains at least one minimal index. Otherwise all its elements would belong to W_g outside g, which has size at most d−1.

Two distinct minimal indices g,h cannot have the same row even on alternative representatives. All rows from all representatives indexed by this common row must miss g by the partition at g, but at h they must together cover g. Consequently A contains at most two minimal indices, since they have only two possible rows B,C.

## A closed component

On the minimal indices draw an edge from g to every minimal member of T_g. Every outdegree is one or two. Take a sink strongly connected component S, so each vertex of S has a predecessor in S and all its outgoing neighbours lie in S. Each g in S satisfies

    W_g ∩ T_g = ∅.

Indeed if p in S points to g, T_g is one of the other two parts at p, disjoint from T_p which contains W_g. If g has two successors their distinct rows are B,C. Each misses W_g, since each is a membership set in the partition at its own origin, which is different from g, and misses g. Thus W_g={g} in this case.

If g has a unique successor j then T_g=W_j. In fact every element of T_g has a minimal index below it, necessarily j by the disjointness just proved and the partition rule at g. If d>1, j must now have just one successor since W_j has size d. Strong connectivity implies either all outdegrees in S are two or all are one. For d=1 only the second case is possible.

### Two successors

Here W_g={g} throughout S. For g in S, every member of T_g therefore equals a minimal successor. Indeed a minimal index below it can only lie in T_g, since W_g misses T_g. This forces d=2. Both further rows B,C likewise consist of successors in S. Hence S is the entire list of seven vertices. Its adjacency matrix M satisfies

    I + M + M² = J

where J is all ones, because the starting vertex, its two successors and their four successors partition V. Multiplying by M−I gives M³=I+J since the row sums are two. Thus there are fourteen closed walks of length three, impossible since they come in triples by cycling the starting point and there are no loops.

### One successor

S is a directed cycle. Its length is at least three, since a row never contains its own index, and for g pointing to j the row T_j must miss g. Each W_j for j in S equals T_p of its predecessor p. It has size d and is disjoint from W_i for every other minimal i. Indeed W_p misses T_p, and for i different from p,j use the partition at p in which j is the sole minimal index in T_p.

If d>1 the cycle has length exactly three, since four disjoint sets of size d exceed 3d+1. Its three sets W_g,W_j,W_k leave one further index m, necessarily minimal since no cycle index is below it. At m the parts T_m,B,C are the three whole sets in some order by the partition rule. Rotate the cycle so T_m=W_j with g pointing to j and j to k. At m all representative rows from indices in W_j are exactly the two possibilities W_k and W_g. Yet at g the very same collection of rows must all miss g. This is impossible.

If d=1 all four indices are minimal. Every vertex j in the cycle has at least two distinct possible successors over all its representatives, by applying the partition at its predecessor, whose row is {j}. These possible edges have no loops or two-cycles, by using the partition for any representative that gives such an edge. For a four-cycle this demands eight directed edges on four vertices, impossible. For a three-cycle the fourth vertex points to a cycle vertex j, so the possible successors of j must miss both its cycle predecessor and the fourth vertex. Only one is left. This also fails, completing the proof.


## Arbitrary support families

For an arbitrary finite list, four high rows suffice to hit every listed support. The first argument gives three rows covering all except possibly the chosen minimal index. The argument for W_j gives a fourth row covering that index. Therefore four high rows suffice for *all* supports, even when infinitely many occur. Indeed in the compact space of quadruples of high ultrafilters, the requirement that some one of them contain a fixed support is clopen. High ultrafilters form a closed subspace of the Stone space by their defining conditions. Finite intersection therefore gives a simultaneous choice. If no finite list of supports is coinitial for inclusion, meaning each finite list admits a support containing no member of the list, three rows suffice instead. Use this extra support as the minimal one.

In particular when infinitely many distinct high supports occur, one fixed high probe sees infinitely many of them in one red sign, taking that probe first in the ordered sampling. Select one representative of each of those supports. Thin them to make their labels back to the fixed probe constant as well. Any two of these representatives see each other in blue in both sampling orders by the common sign from an earlier sample of the fixed probe. Thus observer chains distinguishing the alphabet can be chosen for a countable subfamily, while retaining a common high anchor probe for all its letters. For any finite selection of letters one may sample the anchor at any number of places interspersed with those letters, each step passing arbitrary high tests. Every earlier anchor has the fixed sign to all later letters, and every earlier letter has the second fixed label to all later anchors.

More precisely three rows hit all but at most one support. On each finite list one can leave its chosen minimal support as the only possible omission. For the compactness step take one clopen condition on triples per pair of distinct supports, requiring that the union of the rows hit at least one member of the pair. Consequently the graph on all high probes with an edge for a red label in either sampling order is **seven-colourable**. For a hit take one witnessing row and its red sign, which gives six colours. Give the seventh colour to all probes of the omitted support. These are mutually blue in both orders by blue self-comparison and equality of their unsigned supports.

In the absence of three rows covering everything, compactness gives a finite sublist with the same failure. Every high support contains at least one member of that sublist. Otherwise use this high support as an extra minimal starting index and the three rows cover the sublist. Discard nonminimal members of the sublist. The survivors are all the globally minimal supports and still admit no three-row cover. For any representative of a minimal support, no high probe can give red in both sampling orders with it. Indeed pick the starting sample x generic in that representative, require the label to the other probe as well as all earlier signed-tail conditions, and use the other probe for the sign it realizes at x. This would cover the initial support too.

## Limits of the row argument

The three-times bound is sharp at the level of ordered red rows, even with both signs available and incomparable underlying supports. For even d let the 3d indices form three groups of size d. In each group distinguish two halves. A first-half index targets the next group cyclically, a second-half index the previous group. It sends + to every member of the first half of its target and − to every member of the second half. All other entries are forward blue. There is no all-red ordered triangle because any length-two red path ends in a group different from the target group of its first vertex. Two rows from the two respective halves of the target group always cover the other two groups. Thus the signed-tail row criterion holds even for indices with identical incoming columns, treated as distinct supports. Such supports can be distinguished formally by additional ordinary points, if testing only ordered triangles with an ordinary first point. For each pair of indices from different halves of one group add a point hitting precisely those two with signs + and − respectively. Take d at least four, so this separates all indices. These additional rows satisfy the same triangle criterion and are not rows of high probes.

Conversely a three-row cover need not hold even at the level of an ordered matrix with distinct incomparable columns. Read dots as forward blue. Consider
```
.+-...
....+-
...-.+
+-....
-.+...
...+-.
```
Each row hits only one of the two triples {0,1,2} and {3,4,5}, so four rows are necessary. Every row and its two target rows together hit exactly the other five indices. All all-red ordered triangles are cyclic. These examples assert no realizability under the full network axioms.
