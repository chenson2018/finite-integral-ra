# At most eight high classes and eight low classes

Use the ordinary-anchor no-collision hypothesis, high and low supports, fixed representatives and incoming capacity from [the earlier proof](../eleven.md). The calculation below directly excludes a selection of nine high classes. It needs finiteness of the set of low classes, but no numerical bound on that set. Finiteness follows for instance by applying the earlier six-set gadget to any finite list. The calculation does not use the ten-class enumeration, seven-probe bound, matching bound or block-density estimate.

## Profile constraints

Suppose we have selected nine high classes. Write G_a for the generic ordinary profile at the fixed representative of high class a in this list. Let N(a) be its one or two low targets. Call a low class active if it occurs in some N(a). Draw an edge indexed by a on the active low classes with endpoints N(a), using a loop for a singleton. By the incoming bound the degree at a low vertex is at most four, counting loops twice. The degree sum is eighteen and there are at least five active vertices.

For each incident pair i,k (that is, k in N(i)), take a return with these representatives and middle W_ik. Include all their marks in the generic profiles. With C_ik denoting the label to W_ik, let

    B_ik = {i} ∪ {a among the nine selected classes with C_ik(G_a)=3}.

As before, B_ik is contained in the incoming high indices at k, it contains all whose only low target is k, and it has size at most two. Every point with mark 4 at W_ik hits all high classes in B_ik.

Use distinct samples x,y of the profile G_a, and choose a splitter y→u→x. Let P and Q be the high targets of x and u restricted to the selected indices. They are disjoint because x,y agree in sign to each hit high representative. They each have size at most two, and P omits a because a generic self-label is blue. If either set is empty we may enlarge it to a singleton while keeping these restrictions, since the necessary conditions below become no stronger and the tests on pairs do not apply to singletons. Write U for the active low targets of u. They are disjoint from N(a) for the same reason, and can also be padded to a singleton if empty.

For every W_ik either x or u misses the middle support, since y→u→x forbids all three points lying in that block and x,y have identical profiles. The following alternatives are therefore necessary.

* At a generic profile G_a with high targets P a miss requires a in B_ik or B_ik contained in P, according to whether the blue mark is 3 or 4.
* At a splitter with active low targets U and high targets Q a miss requires k in U or B_ik contained in Q.

In particular all indices outside P and Q have their two endpoints in N(a) union U. At least five edges are internal to this set of at most four vertices. Since four external edges use at most eight more vertices, there are at most twelve active low vertices.

Finally if P={i,j}, x has opposite red signs to later high samples of i,j, as its two targets are distinct. These samples can simultaneously be chosen with their generic profiles G_i,G_j. Thus the three profiles G_a,G_i,G_j contain a directed red two-step path, and at least one of them misses each middle. If Q={i,j}, use the splitter itself as the central point and impose the corresponding condition on u,G_i,G_j. These tests do not depend on the direction of the red path. The same high target sets of G_i and G_j must work at every low vertex.

## Calculation

Run `python3 -B nine.py` with assertions enabled. No data files or third-party libraries are needed. The output here, after about twenty seconds, was

    Counter({0: 31702, 1: 1121, 2: 155})

1. Enumerate graphs on five through twelve vertices with degree at most four. Sort vertices by the label consisting of degree and loop count. Fill the multiplicities from each vertex to later vertices in turn. Later vertices with identical labels and identical previous multiplicities are interchangeable, so assign current multiplicities within each such class in nonincreasing order. At each completed graph the order of high edges can be fixed arbitrarily. Code 0 rejects a graph with some a for which N(a) cannot be extended by two more vertices to induce at least five edges.
2. Enumerate the possible (P,Q,U) for each generic row a and its splitter. At each low vertex k enumerate all vectors of sets B_ik subject to the restrictions above. Remove a row choice if some low vertex has no vector compatible with the two profiles missing each middle between them, and remove a vector if some row has no compatible choice. Iterate until stable. Code 1 means some list is empty.
3. For both central points in each remaining row choice, perform the two-step path test above. For a central point with high pair {i,j}, try all remaining high target sets for G_i and G_j. These choices must allow a vector at every k in which every middle can be missed by at least one of the three profiles. It is safe to use separate vectors in different tests, since the actual vector would always be available. Reject the row choice if either test fails and iterate. Code 2 means some list is empty.

No graph survives. Exchanging the ends gives the same bound for low classes.
