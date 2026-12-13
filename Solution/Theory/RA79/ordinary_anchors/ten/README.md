# Excluding ten high classes

Use the ordinary-anchor no-collision hypothesis and the notation of [the bound of ten](../eleven.md). This argument improves the bound to nine at either end. Its only computation is the undirected multigraph check in this directory. Run `python3 check.py` with assertions enabled. The script needs only the standard library and runs in under one second here.

## The graph

Suppose there are ten high classes. By the previous bound there are at most ten low classes. Use fixed representatives and directed incidences from high to low. Let N(a) be the set of one or two low targets of the generic row of high a. Regard a as an edge on these low vertices, a loop if N(a) is a singleton. Ignore isolated low vertices. The weighted incoming bound of two in the previous proof, multiplied by two, says that the ordinary degree at each low vertex is at most four (a loop contributes two). There are at least five active vertices because the degree sum is twenty.

Use the six-point test at a generic sample x of row a, choosing x,y to agree on all fixed high and low labels and middle marks. Write P=H(x), Q=H(u), S=L(x)∪L(u). Here x and y are distinct, y→u→x, and the two red paths are u→w→s and r→v→u. P and Q are disjoint and likewise the two low target sets are disjoint. This follows by the common sign of x,y to each hit probe. Each set has size at most two.

Call a high edge internal if its target set lies in S. All edges outside P∪Q are internal, so there are at least six internal edges. The degree bound gives |S|≥3 and at most 2|S| internal edges. A repeated profile here or below need only specify finitely many labels.

For each high edge i parallel to a (that is, N(i)=N(a)), **both** gadget paths must hit H_i. If N(a) has two elements, apply the two returns for i. The low signs of x,y at the two targets are opposite, forcing the two paths separately. If N(a) is a singleton, all red neighbours of x or y avoid that low block, forcing the same conclusion. In fact for a singleton low k this applies to every i targeting k. Since the six high sets have total size at most twelve and cover ten indices, at most two indices can be repeated. Thus all but at most two parallel indices must lie in Q.

If k has a loop take a to be that loop. There are exactly three vertices of S and six internal edges. Both P,Q consist entirely of exterior edges since four such edges have to be covered. Thus every index targeting k repeats in the six-point test. There are at most two such indices. Also k has degree four since equality holds in the internal edge count. Hence k has precisely two loops and no other incident edges.

## Finite calculation

Choose any six indices T outside P∪Q. Adjoin two active low vertices to N(a) to form a set containing all targets of T. This is possible even if some of L(u) is inactive, by padding with arbitrary active vertices. Whenever i belongs to T and k belongs to N(a)∩N(i), the mark C_ik at the generic row a is 3. Indeed u misses H_i and L_k, so it hits W_ik. Thus x cannot hit W_ik by the splitter, and x misses H_i as well.

Associate to a the set of demanded pairs (i,k) as just described, omitting i=a. For distinct a,b these demand sets must be disjoint. A common demand would force every point of mark 4 at W_ik to hit three high classes i,a,b, as in the definition of B in the earlier argument.

The script enumerates all multigraphs with the degree, size and loop conditions above. It puts looped vertices last. For loopless vertices it sorts the degrees and fills the edges from each vertex i to later vertices. Vertices of equal degree and identical multiplicities towards the earlier vertices are interchangeable, so it sorts multiplicities from i within each such class. It discards a nonloop edge if the sum of its endpoint degrees is below four, since a four-set containing it could then have degree sum at most eleven, too small for six internal edges.

For each a the script enumerates all possible demand sets, using every choice of two further low vertices and every six indices internal to the resulting set. It requires at least one option for a having a disjoint option at each b distinct from a. It does not need joint consistency of these options. The output gives the two endpoint numbers for each of ten edges, followed by the counts of graphs enumerated, graphs admitting six choices of internal indices for every row, and graphs passing the demand test.

    01 01 01 01 23 23 23 23 45 45
    01 01 01 01 23 23 23 23 44 44
    01 01 01 01 23 23 44 44 55 55
    01 01 01 01 22 22 33 33 44 44
    01 01 02 02 33 33 44 44 55 55
    01 01 23 23 44 44 55 55 66 66
    01 01 22 22 33 33 44 44 55 55
    00 00 11 11 22 22 33 33 44 44
    13974 110 8

Every remaining target set occurs either twice or four times. If a target set occurs twice, adjoining any two low vertices yields at most six internal edges. No third distinct target set is contained in the union of two others. All three assertions are checked directly.

## Pairing the high indices

Call each class of parallel edges a group. At a group of size two, P,Q must be entirely exterior when x is generic from this group, since there are exactly six internal edges. Thus for both generic rows a of the group, both indices i of the group and all k in their target set, C_ik has mark 3 at a. In the notation of the previous proof B_ik is exactly that pair of indices.

At a group of size four the parallel edge count forces Q to consist of two group indices. Therefore there are at most two exterior edges. There are exactly two, since S has at most four vertices, so P consists of the two exterior edges. For each of the four generic rows a of the group, the two group indices i outside its Q have C_ik equal to 3 at a for each common low k. Each column i can take at most two such rows by |B_ik|≤2, so these are exactly the mark-3 entries. In particular B_ik consists of precisely those two rows and includes i. It is independent of the choice of k in the group.

For each row a, at each i in its Q, the mark at a is red. It cannot be 4, since P is exterior, and it is not one of the two entries 3. The splitter u therefore misses W_ik and L_k and has C_ik(u)=4. Thus B_ik is contained in Q and equals Q. For a row whose index belongs to this Q, its own two-element splitter set is disjoint from Q, since it has mark 3 at both columns of Q. Applying the same argument to that row shows that the other two indices are paired as well. Hence in every group B_ik is its fixed pair containing i. There are five pairs in total.

For any generic row a, P is itself one of these five pairs, and its group differs from that of a. Indeed P consists of two exterior edges in both cases. For any i in P choose k in N(i) outside S. Then u misses both L_k and H_i, so hits W_ik. Thus x misses W_ik and L_k, giving C_ik(x)=4 and forcing B_ik⊆P.

## Finishing the cases

Write G_a for the generic ordinary profile of high a. Suppose G_a targets the high pair P={i,j}. Then x of profile G_a has opposite red signs to samples of i and j. Therefore at each middle W at least one of G_a,G_i,G_j misses W. Otherwise x has red contacts of both directions inside a single block, using samples after x and taken with their prescribed generic profiles.

The low target sets of these three profiles are N(a),N(i),N(i), since N(i)=N(j). Every other group has a low target k outside N(a)∪N(i). For any high pair D in such a group, choose an index h in D. None of the three profiles hits L_k. At least one misses W_hk and must therefore have mark 4 there. This forces its high target pair to equal D. The profile G_a already targets P. Consequently all pairs in groups other than the two named groups must be targeted by G_i or G_j.

If all five groups have size two, this requires three pairs from two profiles. If one group has size four, take a in any of the other three groups. Its high target pair must belong to the size-four group, since otherwise there are again three further pairs. The chosen pair inside that group must send its two generic rows to the other two size-two groups. Thus distinct size-two groups must select distinct pairs in the size-four group, impossible for three groups and two pairs.

Finally suppose there are two groups of size four and one group of size two. By the displayed graph list their low target sets are mutually disjoint. Each four-index group uses two low vertices. For a generic sample x from the first four-index group, Q lies inside this group and S induces eight edges. Therefore L(u) must equal the two low targets of the second four-index group and P must be the remaining size-two group.

We may ensure u has a recurrent profile. Take the finite list of all high, low and middle labels used in this proof. The union F of all finite profile classes is finite. Choose x,y in the same required generic profile outside F and agreeing on their labels to F. No splitter u can lie in F. Thus there are two distinct points of u's profile to which the same test applies. For these points the parallel count in the second size-four group is identical, since both signs on its low targets are present. The high target set of u must now be the remaining size-two group, contradicting Q lying inside the first group.

This excludes ten high classes. The dual argument excludes ten low classes.
