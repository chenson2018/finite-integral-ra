# Excluding eight high classes

Use [the nine-class calculation](nine.md), including the no-collision assumption at ordinary anchors. Both ends have at most eight classes. Suppose there are eight high classes. Unlike the previous calculation we now retain all high classes, so the high targets of each ordinary point and of each generic row are nonempty.

## Reproduction

Run in this directory, with assertions enabled.

    g++ -std=c++17 -Wall -Wextra -O3 incidence.cpp -o incidence
    python3 -B graphs.py 8 | ./incidence 8

The graph generator is standard-library Python 3. The C++17 checker uses GNU bit-counting builtins. No precomputed input is needed. The calculation took about two seconds after compilation here. The output is

    1 1 2 2 4 4 8 16 | 64
    1 1 2 2 4 4 24 40 | 64
    1 1 2 2 4 4 8 48 | 64
    1 1 2 2 4 4 24 96 | 64
    3207 45 4 1691911 11 256

Each row before the last gives the eight target sets N(a) as bit masks on the active low vertices and then the number of remaining high target assignments. The last line counts input graphs, graphs passing the initial tests, graphs with a remaining assignment, fixed collections of column vectors passing the splitter test, such collections passing the path test, and remaining high target assignments.

## Restrictions used

The data are as in the nine-class argument. For a generic high sample x from row a and a splitter y→u→x with y of the same profile, write P=H(x), Q=H(u), U for the active part of L(u). The set U may be empty, since a splitter may have no active low target.

The following refinements are used.

1. On an actual red edge, two endpoints cannot have the same pair of high targets. A red arrow requires opposite prescribed signs at the endpoints for each common target, and two such common targets would require the same red sign twice in a single row. Nor can they have a common target if either target set is a singleton, since a singleton may switch signs. The same holds on the low side. This is `red`.
2. Any point with high target i is red to a later sample of high i. Test the low target sets on this required red edge. As in the incoming bound, an ordinary point hitting L_k cannot hit two distinct high supports incoming at k. These are the tests in `valid`.
3. If an ordinary point is a high singleton at i, then some incident k has B_ik={i}. Indeed that point is red to a sample of high i, hence it must miss some low target k of the sample by rule 1. The overlap lemma precludes a red mark at W_ik, because the point can change its sign to H_i. Thus its mark there is 4, forcing B_ik to be a subset of {i}.

For the first two rules the checker uses a fresh inactive bit if U is a singleton. This allows every actual low target set with exactly that one active target. It even permits red edges that the actual singleton might exclude, which is harmless. For empty U no low endpoint of a generic high row can be shared with the splitter. The mask `low[0]` is zero, so no miss is inferred from low targets at an empty U.

## Stages

1. The generator uses the same enumeration by degree, loop count and edge multiplicities as in the preceding proof. It retains graphs where every edge can be included in a set of at most four vertices with at least four internal edges. This is necessary by the splitter argument, because P and Q cover all exterior edges.
2. Generate all possible incident sets B_ik of size at most two, containing i and all the indices whose only low target is k. Keep their choices together for each k. At a fixed k there are at most four incoming indices, so each i gives at most four possible B_ik. There are at most sixteen incidences. Thus one bit per possible (i,k,B_ik) fits into sixty-four bits. A vector at k contains one chosen bit for every i incident to k.
3. For each generic high row a, `makeRows` tries triples P,Q,U subject to the first two rules, disjoint P and Q, disjoint N(a) and U, a outside P, and the exterior-edge condition. In the bit mask representing which middle supports a profile can miss, `hit[P]` permits B_ik contained in P and `generic[a]` permits a in B_ik. For a splitter, `hit[Q]` and `low[U]` permit B_ik contained in Q and k in U respectively. Their union is exactly the information used by the prior splitter test.
4. Apply the preceding splitter and path tests, now also using the red edge rules on a path through a centre with a pair of high targets. A path through the generic sample and one through its splitter are tested separately. Either test may use any remaining compatible choices for the other two generic high rows and any remaining incident vectors at each k. Iterate while row options shrink.
5. Choose an actual vector at each k. All eight rows must now retain options under the splitter test for this same collection of vectors. Apply the path tests to these reduced lists.
6. Finally fix one remaining P for each row. Check rule 3 and all red edges between generic profiles forced by the high target sets. Recheck the paths centred at a generic high profile with two high targets, using these fixed choices. The test `residual` asserts the following consequence for every surviving assignment.

## Residual structure and changing a representative

There are three disjoint pairs of high indices such that the two members of each pair have a common singleton low target and no other high index targets that low. Denote the two unpaired high indices by i,j. All eight generic high rows have a singleton high target belonging to {i,j}. Since they cannot target themselves, the generic rows at i and j target one another.

Choose a generic ordinary point x of a paired high row. Name its singleton high target i. Choose a different pair, one of its members h and their common low target k. Fix the middle W_hk using the original representatives. We may require x to have the generic profile on these probes. Since x misses H_h and L_k, it hits W_hk.

Change the representative of i so that x has the opposite sign to it. The six paired high rows retain their low targets and hence their three pairs, since the two loops already exhaust the degree of the corresponding low vertices. The residual structure applies again to this selection of representatives, with the same two unpaired indices i,j. Thus the new generic row of i also has j as its sole high target. The middle W_hk may be kept fixed throughout, since its two representatives did not change.

The generic samples at i and j miss H_h and L_k for both choices, so both generic rows hit W_hk. They have an actual red edge by sampling i first and j later. Therefore their signs to W_hk are opposite, and the fixed sign at j forces the same sign at i under either choice. But x is red to a later sample at i, and both x and that sample hit W_hk. The signs to W_hk force their mutual red orientation. This contradicts the prescribed change of sign at x.

Thus there are at most seven unsigned classes at each end under the ordinary-anchor no-collision hypothesis.
