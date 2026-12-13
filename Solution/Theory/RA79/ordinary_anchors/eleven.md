# At most ten classes per end

Assume that no two probes at one end with distinct unsigned columns have the same red sign to a fixed ordinary point. Write H_i,L_j for high and low unsigned supports. Every ordinary point x belongs to at least one and at most two high supports, and similarly at the low end. Denote their index sets by H(x), L(x). If x belongs to two classes then their signs at x are fixed and opposite. If it belongs to only one, that class can realize either sign at x by changing representative. Each red support is a block. Internally a red arrow goes from the points labelled 2 to those labelled 1, called sources and sinks respectively.

For the proof it suffices to take any eleven distinct high classes and ignore the others. H(x) below is restricted to the eleven indices, so may be empty. Take one representative at each end for the chosen high and all low classes. The [twelve-point test](../TwelvePoints.lean) has already bounded each end by 24 supports, so we can select the representatives before taking any limits. Each generic sample of a fixed high probe has a fixed low target set of size one or two. Here and throughout, statements about several marks at a generic sample use the intersection of finitely many large sets of that probe. We may take distinct ordinary x,y from such an intersection.

Write i→j for the incidence in which the generic sample of high i hits L_j. Choose one mixed return for each such incidence and denote the label to its middle W_ij by C_ij. Then C_ij=4 forces membership in H_i and C_ij=3 forces membership in L_j. Both marks occur by the two-block obstruction, and the three supports cover the base. The fixed high and low representatives realizing an incidence are the marginals of the return, by taking the high sample first and the low sample afterwards.

The Lean theorem [atMostTen](../Ten.lean) bounds the number of classes at each end. The proof below also names the sets used in [the ten-class analysis](ten/README.md).

## Overlaps and low incidence counts

A point hitting both H_i and W_ij has opposite signs to them for every representative of H_i, and dually for L_j. Indeed suppose x has label 1 to both. Every z with x→z misses both, by the red triangle rule, so C_ij(z)=3 and z belongs to L_j. If y is blue to x, witnesses of both red signs from y among such z force y to miss L_j. Also take x→z with y<z. If y is blue to W_ij, transitivity on a blue triangle forces C_ij(y)=3, impossible. Hence every blue neighbour of x belongs to W_ij. Choose a blue neighbour y, and witnesses p→y→q both blue to x. This contradicts the block property of W_ij. Reverse red or exchange ends for the other cases. In particular a singleton in L_j misses W_ij. It also misses H_i for every incoming i→j. In fact, no ordinary red neighbour of a singleton x in L_j can hit L_j. An internal red arrow fixes the signs of both endpoints to *every* representative of the support by cyclicity. Thus neither endpoint can be a singleton. Since the high i sample belongs to L_j generically, x cannot be red to high i. Consequently C_ij(x)=3.

Fix a low j and let A be the set of its incoming high indices. For each i in A put

    B_i = {i} ∪ {a in A such that C_ij is 3 on generic samples of high a}.

Every ordinary z with C_ij(z)=4 must hit all high classes of B_i. Indeed z hits H_i by the return, and a later high sample of a with mark 3 cannot be above z in blue by the blue triangle with W_ij. Thus |B_i|≤2. For ordinary z in L_j, it hits at most one of the H_i with i in A. If two, its signs to the two fixed high representatives would be opposite, yet both would be opposite to its sign to L_j by the contact triangles. Consequently if a generic row from A has mark 4 in column i, then B_i={i}. Also each row has at most one mark 4.

Each row has at most two red marks. Indeed choose distinct x,y from that high probe agreeing on all marks and their red sign to L_j. They are blue. A splitter y→u→x cannot hit any probe to which x and y give the same red sign, in particular L_j and every red middle on this row. Thus for every red column i its mark at u is 4 and B_i is contained in H(u). In particular the union of B_i over those columns has size at most two.

It follows that |A|≤4. It suffices to check any five of its indices, restricted to the corresponding rows and columns. Each row has at least two marks 3 and each column at most two, so equality holds everywhere. Every column then has |B_i|=2, precluding all marks 4. This contradicts the limit of two red marks per row.

If high a has just j as a low target then every B_i contains a, by the singleton observation. If two such high indices occur, |A|≤2 since B_i contains i and both of them. If just one occurs, |A|≤3. Otherwise choose an incoming b distinct from a and two further incoming indices i,h distinct from a,b. Columns i and h have B_i={i,a} and B_h={h,a}. In row b neither column can have mark 3 or 4. The union of the B sets at red marks then has size at least three, impossible.

Give each high row one unit of weight divided equally among its low targets. The preceding bounds show that every low index receives at most two units.

## Repeated profiles and the six-point test

Choose any high generic row and distinct ordinary x,y in it agreeing on their low targets, the signs to those targets, and every C_ij. Then x,y are blue. Choose

    y → u → x
    x → v → u
    u → w → y
    y → r → v
    w → s → x.

The two cyclic completers make y,v blue and x,w blue, so the last two demands are possible. For every i not in H(x) choose any low target j of row i. Thus x and y share either a low or a middle block with the same role. If sources then u,w,s all avoid that block and u→w→s cannot lie in the other block. At least one of u,w,s hits H_i. For sinks use r→v→u instead. Consequently the six sets H(x),H(u),H(v),H(w),H(r),H(s) cover the eleven indices. Each has size at most two, so at most one index can occur in more than one of these sets.

Let S=L(x)∪L(u). Every row i outside H(x)∪H(u) has all low targets in S. For if i→j with j outside S, the return forces both x and u into W_ij, impossible because x and y have the same red sign there and y→u→x. Thus at least seven of the eleven high rows have all low targets in S. By the weight bound |S|≥4, so x has two low targets. This applies to every high generic row.

## The multigraph

Regard each high index as an undirected edge between its two distinct low targets. There are eleven edges counted with multiplicity. Each low degree is at most four. For each edge {k,l} the preceding construction gives a four-set S containing that edge and inducing at least seven edges. Therefore some parallel edges exist.

Take any parallel class of size at least two and use x,y from a row of that class. For every high i of the class the returns to k and l have x,y in opposite roles in those two low blocks. Therefore both paths u→w→s and r→v→u must hit H_i, by the same block argument. At most one index of this parallel class can miss H(u), since each such index must repeat in the six sets. Thus at least one of the two high positions available at u is taken by an edge internal to S.

Every edge external to S (at least one endpoint outside S) lies in H(x)∪H(u), so there are at most three external edges. At least eight are internal. The degree bound gives exactly eight internal edges, and no edge joins S to its complement. Also no edge can have multiplicity three or more, since using the same argument at such a class would require both positions of H(u) to be internal and would force at least nine internal edges.

The three external edges are entirely outside S. Pick one of them and take its own four-set. It contains at most two vertices of S, hence at most two edges internal to S by the multiplicity bound. It also contains at most the three external edges and no crossing edges. This contradicts the required seven edges. Thus there cannot be eleven high classes. Exchanging high and low gives the bound at both ends.
