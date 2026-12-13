# No construction with finitely many independent generic linear orders and finitely many sorts

This is a finite computer-assisted proof, independent of the alternation results. The only network inputs are the triangle and witness rules, extreme availability and the elementary arguments at the start of `GenericOrders.md`. This computation is separate from Lean. A standalone verifier is [generic_orders.cpp](generic_orders.cpp). It uses GNU libstdc++ for its bitset iterators and about 140 MB of memory. It needs no solver, precomputed data, or other files.

```sh
cd Solution/Theory/RA79
g++ -std=c++17 -O3 -march=native generic_orders.cpp -o /tmp/generic_orders
/tmp/generic_orders
```

## Claim and hypotheses

Use the convention of [GenericOrders.md](GenericOrders.md). Each point has a sort in a finite set. There are finitely many total orders. Every finite arrangement of sorts and all those orders occurs on a set of distinct points. The edge label on distinct points depends only on the two sorts and the vector of comparisons. No extension property for the orders over an individual configuration is assumed. Under these hypotheses there is no nonempty representation of 79₈₃. There is no fixed upper bound on the finite number of sorts. Only the availability argument requires finiteness of the set of sorts. With zero orders a pair within a sort would have a self-converse diversity atom, which is impossible.

Use labels 1 and 2 for the two red directions, and 3 and 4 for forward and reverse blue. A comparison from x to y has bit + when x precedes y. Write T(c,b,a) for the triangle rule with labels c on x,y, b on y,z, a on x,z.

## Choosing two sorts

Within each sort every comparison vector gives a blue edge, by repeating it on a triple. The vectors giving 3 form a subcube since for any two leg vectors giving 3 one can choose each coordinate of the chord from either leg. Reversal gives the other half of the cube. Thus internal blue uses one oriented order. If both blue directions occur between sorts A,B, they follow the internal order of A and that of B. To see this at A, put two points of A on the prescribed sides of the same point of B with the two different blue labels. The two A points must have the forced blue order to avoid a blue cycle, so their respective comparison bits in the internal order of A must enforce that order.

Recall the propagation and availability arguments of `GenericOrders.md`. A sort H is high if there is a comparison vector p such that f_HC(p) ≠ 3 for every sort C. Read p from H towards C. Taking C = H shows that this direction puts H above the sample in its own internal order. Then **every** blue successor of H is later in its internal order. Flip any comparison bit other than that internal order. Orient the bit so a placement b of H was above the sample in the original direction p, below it in the new direction q. If b can now be below C in blue, the original label to C had to be red by the preceding no-switch argument. Reverse red to make it 1. Take x,y of C with x above y in this bit and demand x < z → y. In a fresh copy place b in direction p from the entire triple, obtaining b → y and thus z < b. If z is above y in this bit, putting b between them still gives b → y and z < b by no-switch on H and the sort of z. So placing b between y and x, avoiding z, gives z < b < x < z either way. Thus the new direction is still high. Repeating this argument gives all directions with the same internal bit, proving the propagation claim. Dually every blue predecessor of a low sort is earlier in its internal order.

For each sort A and either red sign we can find a pair of that sign from A to a high sort, with the second point above the first in the high sort’s internal order. Choose simultaneously a point of A and one point of each sort in each of the possible comparison patterns (orthants) about that point. Choose a high extreme over that sample in the required signed neighbourhood of the point. Its sort is high in its direction towards the point, by testing the samples in the opposite orthant. Use the dual argument to find a low sort L, then high availability at L to choose H with a red contact as above. The two oriented internal orders cannot be equal, since a blue return h < w < l would then require h earlier than l, contrary to the choice of H.

Call these oriented orders i and j respectively. Keep the internal order of H as the first free coordinate, oriented positively. If the internal order of L is on a distinct coordinate, keep it as the second free coordinate, oriented positively. Otherwise it is the reverse of the first and we can use any spare coordinate as the second one. If there is no spare coordinate, add a formal dummy bit ignored by every label function. Every test and witness on the two free coordinates still works because comparisons on the dummy bit can be chosen freely subject only to transitivity.

In the next two arguments, change only the indicated comparisons. All the other comparisons stay fixed.

**No blue edge from H to L is forward.** For opposite orders this is immediate by propagation. For distinct coordinates a forward blue edge would increase in both. Flip each bit separately. Each result must be red by propagation and no-switch, say d_i and d_j respectively. Demand a two-leg path on the original blue edge with labels d_j then d_i. The middle w must be strictly between the endpoints in each order since otherwise one could flip the corresponding chord bit without changing the legs, contradicting red cyclicity. Flip the first leg in i. It must become blue, since it can now be combined with the original second leg to give chord d_i. Propagation makes the new label 4. Dually flipping the second leg in j forces 4. Both changed legs are compatible with the original chord, giving a blue cycle. In this step a chord is the direct edge between the endpoints of a two-leg path.

**A useful monotonicity condition holds even for a third sort B.** If a comparison on H,B gives red, change the i bit to +. The new label cannot be 4. Take a blue return h < w < b on the red edge. Since h precedes w in i, the chord can have bit + in i while both leg vectors stay unchanged. No blue cycle is allowed. Dually on L,B after a red comparison one can set the j bit to − without obtaining 3. In particular on H,L red is preserved when setting i to + or j to + since forward blue is impossible. Thus the vector (++) may be assumed red. For opposite orders this uses a flip of the unused coordinate’s orientation if necessary. Reverse red signs once to make the (++) label 1.

## Positions and their tables

For two orders we could work with one table for each pair of sorts. With additional orders we allow a different table for each pair of positions. This distinction lets the same check work for any finite number of orders.

A finite configuration consists of a finite list of positions, each bearing a sort, with a total order on the positions for every remaining (frozen) coordinate. On each pair of distinct positions record the table of four labels as the two free bits vary. The frozen comparisons for this pair are those in the configuration. Assign the internal order code as before if the internal coordinate of the sort is free. Assign the code 0 to every position whose internal order lies among the frozen coordinates.

Three facts justify the finite checks.

1. The tables on a triple of distinct positions satisfy the usual compatibility condition. Indeed we may assign the two free total orders independently on the triple while all frozen orders are unchanged. Every resulting pattern occurs by genericity.
2. The table on each pair passes the usual `sides` test using the assigned codes. At an endpoint with a free internal order we may duplicate that position, keeping both copies on the same side of the opposite position in every frozen order. Their mutual comparison on the free coordinates is arbitrary subject to transitivity. This gives the required triangle law. At an endpoint whose internal order is frozen, **at most one blue sign occurs anywhere in the table**. Two opposite blue signs would require the two copies to lie on opposite sides of the opposite position in the internal order, by the no-switch argument. Consequently every internal order code passes at that endpoint. A triangle with this endpoint duplicated cannot be all red, and if all blue it has the opposite position as source or sink.
3. For any demand at a pair of distinct positions we may extend the configuration by a **new** position meeting the demand. Realize just the pair with the prescribed free bits and its frozen comparisons. Obtain the witness in the network. Give the new position that witness's sort. In each frozen order insert the new position with the witness's comparisons to the two prescribed endpoints. There is always a place to do so, since only those two comparisons are prescribed in that order. In particular other positions do not obstruct insertion, even if the witness sort has already appeared. On the two free coordinates the witness's comparisons furnish the required entry of `Give`. This extension does not change any table between old positions.

The last fact is why requests on the diagonal of a position must be omitted. A witness over two copies of one position could separate the copies in a frozen coordinate. No single table from that position need describe both legs.

## Table check

A table F on positions A,B lists the labels for comparisons in order (--),(+−),(−+),(++). In the code comparisons are two-bit numbers with the first coordinate in the low bit, so + means a bit is set. Each table is a byte with the label minus one in the corresponding successive 2-bit fields. The four internal order codes are numbered 0 and 1 for the two coordinates, 2 and 3 for their reverses.

For a table F call (p,a,b) a demand if T(F(p),b,a) holds and a and b are both diversity labels (1 through 4 before encoding). For every such demand saturation on two points of the prescribed sorts with comparison p gives a witness z, with a from the first endpoint to z and b from the second to z. The product being tested is F(p) ≤ a ∘ converse(b). In particular labels 3,4 lead to a path x < z < y since b is read from y to z. This convention differs from listing steps along the path as in parts of GenericOrders.md. This test applies to distinct points of the same sort too.

For three position tables F on A,B and U,V from A,B respectively to C, the possible triples of comparisons p,q,r on AB,BC,AC are those in which each bit of r equals the corresponding bit of p or q. Thus

    Give(F,U,V) = { (p,U(r),V(q)) for all such p,q,r }.

The tables are compatible only if this set is contained in the demands of F. This uses arbitrary finite copies of the primitive orders. Compute this test for all triples of bytes, and store Give for compatible triples. The test `sides` for a table F on A,B uses the same rule on A,A,B and A,B,B with the two prescribed internal tables. The functions `high`, `low`, and `mixed` implement precisely the propagation, monotonicity, and direction exclusions above.

For a list of fixed positions called anchors, a row for any further position consists of its internal order code and its tables from each anchor. Repetitions are allowed. Start with H,L as anchors and fix one of the allowed tables F on them. List all rows satisfying the tests above. The table between two candidate rows d,e must pass the `sides` test and be compatible with every anchor taken separately. These options are computed in `Frame::options`.

For each row d, demand every product on every pair of distinct positions among the anchors and d. Each demand must be covered by Give for some current row e and a possible table from d to e. Different demands may use different rows and different tables. Discard d if this fails. Repeat until stable or some demand on an anchor pair has no remaining row. This is `supported` and `prune`. Sorting demands and checking rows lazily does not change the test. For a fixed actual configuration of the anchors, every one-position extension has a row that always survives pruning. Indeed extend once more to meet any requested product on distinct positions, using fact 3. The witness position has a surviving row by induction and the table relating the two extra positions is allowed by facts 1 and 2. This proves the invariant at the next pruning step. On choosing a new anchor, every actual extension of the larger configuration is included by restricting to the old anchors and checking its table to the new anchor. Thus the search can reject only impossible configurations.

If the pair of anchors survives, select one red comparison p and require a forward blue return, so the two labels to the witness must be 3 and 4. Try each surviving row that can give this demand as a third anchor W. Extend every remaining row, including the promoted one, in all possible ways by a table from W, then repeat the same elimination. If three anchors survive, select the anchor product with the fewest remaining witnesses and try each such row as a fourth anchor, extending and eliminating once more. Every branch fails. There is no bound on the total number of sorts in this reasoning.

## Audit counts

There are 17 initial tables for distinct coordinates and 10 for opposite orientations. The following six survive the pair check, using the byte and bit conventions above. The last column counts the return rows that survive the triple check.

| Low order | Table | Surviving rows | Chosen comparison | Return rows tried | Surviving triples |
|---|---:|---:|---:|---:|---:|
| 1 | 0 | 1154 | 0 | 32 | 2 |
| 1 | 15 | 1044 | 2 | 20 | 0 |
| 1 | 51 | 1044 | 1 | 20 | 0 |
| 1 | 63 | 814 | 3 | 10 | 0 |
| 2 | 0 | 1122 | 0 | 36 | 4 |
| 2 | 17 | 718 | 0 | 24 | 0 |

For low order 1 the two surviving triples have return rows (0,187,15) and (1,153,175), each leaving 2395 candidate rows and a product with nine possible witnesses. For low order 2 the triples with (0,187,204) and (2,153,238) leave 1257 rows each and a product with two witnesses. The remaining triples with (0,187,221) and (2,136,238) leave 2571 rows each and a product with just one witness. Every one of the 24 fourth-anchor branches fails.

This excludes every finite number of generic orders under the stated hypotheses. It does not decide representability by arbitrary networks.
