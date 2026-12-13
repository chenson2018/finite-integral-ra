# Odd cycles of reciprocal red contacts

At either blue end there are no five probes H₀,…,H₄, indexed modulo five, whose consecutive pairs give red in both sampling orders and whose nonconsecutive pairs give blue in both orders. Either red orientation is allowed at every ordered red entry. The result uses no bound on the number of probes and no restriction on the opposite blue end.

More generally, consider any set of probes at this end on which the two sampling orders always agree in colour. Join two probes if their ordered entries are red. **If this graph has no triangle then it is bipartite.** In fact it has no induced odd cycle of length at least five. Only the five-cycle case needs computation. The argument for longer cycles follows at the end. Here the agreement in colour includes nonedges, so a pair having just one red order is outside the hypothesis.

The verification of the five-cycle case is a finite calculation outside Lean. Run `python3 -B check.py` with Python 3.10 or later. It uses only the standard library.

    Probes 25 nodes 1269 surviving tables 0

## Finding a row of opposite signs

The support A_j of H_j consists of the ordinary points seen in red by that high probe. Recall the ordinary signed-tail lemma in [TailForcing.lean](../TailForcing.lean). If x is outside A_j and p<x for some p in A_j, then one entire sufficiently late signed neighbourhood of x is in A_j. Indeed if both signs have arbitrarily late points outside A_j, take one per sign so late that any later member of its signed order is high over p. Sample h from H_j red to p, above x and above the two points, and take h<w<p. The square p<x<h<w<p forces w red to x. By the blue path through h, w must follow the chosen neighbour of that sign in their common blue order. This contradicts w<p.

Suppose H_i has the same red sign d towards both neighbours. Then A_{i+2} and A_{i−2} intersect. Indeed for each of these two supports one may first choose a point in it outside A_i, by sampling the other of H_{i+2} and H_{i−2}. Take an ordinary sample x of H_i above both points, outside both supports, and with sign d towards H_{i+1} and H_{i−1}. The signed-tail lemma applies to both supports at x. Neither can contain the entire d-tail. For example H_{i−1} gives arbitrarily late d-neighbours of x outside A_{i+2}. Similarly use H_{i+1} for A_{i−2}. Thus the opposite signed tail at x is eventually in both supports, proving the intersection.

It follows that the two ordered labels on the opposite edge i+2,i−2 are opposite signs. Indeed a common ordinary contact completes a red triangle in either sampling order. If every row had equal signs towards its two neighbours, this would apply to every edge, so these row signs would alternate around an odd cycle. Thus some row has opposite signs. Renumber the cycle to put it at 0 with forward red towards 1 and reverse red towards 4. Every other row remains unrestricted.

## Simultaneous choices

Use an ultrafilter for each probe. For every point x and each red direction d, first fix a low ultrafilter B(x,d) concentrated on d-neighbours of x. This is possible by extreme sampling in a signed red neighbourhood. In particular such an ultrafilter can test any finite set depending on x. Use all ten choices (i,d) with 0 ≤ i < 5 and d in {1,2}, where 1 denotes the forward red arrow and 2 the reverse.

For each choice, sample h from H_i and then l from B(h,d). Take any witness h<w<l, where < denotes forward blue. We now have an ultrafilter on triples with a high, middle and low marginal. Write L for the low marginal and W for the middle marginal for this choice. Each high marginal is exactly the original H_i. The marginals L and W are nonprincipal. This is immediate for L by extremality. For W, an eventual constant value w would contradict h<w when h is tested over w. No distinctness of the twenty-five ultrafilters is required.

This construction is made **before** any application of the cut argument below. In particular the low choice for one return can pass tests on behalf of the cut resulting from a different return or itself.

## Table rules

For any two marginals P,Q write [P,Q] for the eventual label from a sample of P to a subsequent sample of Q, using independent ordered sampling. All these entries are nonidentity. They need not be exchanged by taking converses. Each diagonal label is blue, since a red one would give three equal red labels on a transitive triangle. A high column has labels 1,2,3 only and a low one 1,2,4 only, where 3 is forward blue and 4 reverse blue.

Write T(a,b,c) for legality on a triple with successive labels a,b and direct label c. All mixed triples are legal. A red triple requires a=b and c different. A blue triple requires c=a if a=b. Every ordered triple i,j,k satisfies

    T([i,j],[j,k],[i,k]).

If the marginals i,j admit **joint** samples with prescribed label d from i to j, take a sample of any k before the pair or after the pair. This gives

    T([k,i],d,[k,j]),   T(d,[j,k],[i,k]).

The ultrafilter of the pair need not be the ordered product, and no condition [i,j]=d is imposed. These tests apply to all three pairs (H_i,L), (H_i,W), (W,L) in each mixed return with joint labels d,3,3 respectively.

## Control of the two ends

For any one of the returns, partition ordinary points by their eventual relation to its middle w. Let U consist of points above w, D of points below w, and R of red neighbours of w. Then U lies in the red support of the corresponding high marginal, since h<w<x forces h red to a tested x. D lies in the red support of the low marginal by reversal. Also R lies in the red support of W. All three are blocks, meaning no member has both incoming and outgoing red arrows within the set. Both U and D are nonempty by the [two-block obstruction](../TwelvePoints.lean). The blue triangle rule forbids u<v for u in U and v in D.

Suppose the label from x to W is a red direction a. No a-neighbour of x can be in R, by the red triangle rule. A mixed witness gives an a-neighbour y above a fixed member of U. Every sufficiently high a-neighbour of x is later than y in this signed red neighbourhood, which is linearly ordered by blue. Such a point cannot belong to D, first by the cut at y and then by the cut at every later point, hence it lies in U. Dually every sufficiently low a-neighbour belongs to D. This is the [signed-neighbour control lemma](../Overlaps.lean) for a return cut.

Apply this to generic x from H_j with [H_j,W]=a. Every neighbouring cycle probe H_k with [H_j,H_k]=a sends its subsequent sample into U. Thus [H_k,W]=4. Also, whenever (j,a) is among the ten return choices, B(x,a) concentrates on D for generic x. Projecting the ordered choice x followed by its low neighbour shows that the corresponding L has label 3 to W. This holds for each of the ten W, with no condition on whether its own high marginal is H_j.

## Finite verification

The variables are the 625 ordered entries, encoded by masks of possible labels. The first five indices are the H_i. Each listed return adds L then W. The procedure builds the preceding requirements word for word. For each constraint it enumerates the tuples still permitted by its coordinate masks and removes values occurring in no legal tuple. Repeated coordinates can only weaken this projection test. Every change requeues all affected constraints. An empty relation or empty mask rules out the branch. Otherwise a nonsingleton mask branches on each of its labels. The activity and number of constraints incident on a cell affect only the order. Every branch fails.
## Longer induced cycles

Now take n ≥ 6 with indices modulo n. Suppose that exactly the consecutive pairs are red, in both sampling orders. In row i the signs towards i−1 and i+1 must be equal. Otherwise a generic sample x from H_i misses A_{i+3} and is above some member of A_{i+3}, since H_{i+4} hits i+3 and misses i. The signed-tail lemma would put one whole signed tail at x in A_{i+3}. Yet H_{i−1} and H_{i+1} give arbitrarily late samples of both signs outside that support.

Fix i. For each nonneighbour j distinct from i there is a member of A_j outside A_i. Indeed at least one of the two neighbours of j is not a neighbour of i, as distinct vertices of this cycle cannot have the same two neighbours. Use a sample from that probe. Take a generic x from H_i above all these chosen points and outside all the corresponding A_j, with the common red sign towards the two neighbours of i. Each A_j must contain a whole signed tail at x. At least one neighbour of i misses j, so this tail must be of the opposite sign. Thus **all nonneighbour supports of i share a contact**, by taking a point late enough in this one signed order.

Each consecutive pair consists of two nonneighbours of some i. The preceding common contact forces the ordered red labels on that pair to be opposite. Hence the row signs alternate around the cycle. In particular n is even.

Finally a graph with a shortest odd cycle has no chord on that cycle, since a chord would give a shorter odd cycle. In the absence of triangles the five-cycle calculation and the longer-cycle argument therefore exclude every odd cycle. This proves the bipartite assertion, also for an infinite set of probes.

## Directed paths when just one order can be red

One can also allow one-way red entries off the path. Consider a list H₀,…,H_{n−1} with

    [H_i,H_{i+1}] = 1,     [H_{i+1},H_i] = 2.

For each nonconsecutive pair require at least one sampling order to give blue. When **n ≥ 8** there are just two possible ordered tables. Up to reversing the list and exchanging the red labels, the table is

* 1 if j−i is congruent to 1 modulo three,
* 2 if j=i−1,
* 3 otherwise,

where i is sampled first and j second. This describes necessary possibilities only.

For a cycle require the displayed pair of labels also from the last vertex to the first and back. Allow the same freedom on all nonconsecutive pairs. **Every such cycle on at least seven vertices has length divisible by three.** The path and cycle statements here require the arrows on consecutive pairs to run consistently. They do not imply bipartiteness when arbitrary one-way red contacts on nonedges are allowed.

Run `python3 -B paths.py` in this directory. It uses [check.py](check.py) for the seven-cycle and the same triangle test elsewhere. The outputs are

    Path 2 tables 1
    Path 3 tables 3
    Path 4 tables 13
    Path 5 tables 73
    Path 6 tables 32
    Cycle 7 tables 2
    Probes 13 nodes 1 surviving tables 0
    Path 7 tables 8
    Cycle 8 tables 0
    Path 8 tables 2
    Endpoint distance 8 tables 1
    Endpoint distance 9 tables 1
    Endpoint distance 10 tables 1
    Endpoint distance 11 tables 1
    Endpoint distance 12 tables 1

The test `admissible` checks the ordered triangles and a consequence of the signed-tail lemma. Suppose row i misses column j and some row hits j but misses i. This gives an ordinary point p in A_j outside A_i. A generic sample x of H_i can be chosen above p and outside A_j. One sign at x has a tail in A_j. Thus among the red targets of i whose rows miss j one cannot see both signs. Indeed samples of two such targets could be taken after x, arbitrarily late in both signed orders outside A_j. These tests stay necessary on every subtable, so `extend` may impose them as soon as it has completed a suffix of the new table.

For the path on eight vertices the two remaining tables are precisely the one displayed and its reversal with exchanged red signs. To extend by induction, let a longer path have endpoints 0 and d with d ≥ 8. Its prefix and suffix with one endpoint deleted have known forms. They must be of the same form, since their overlap already distinguishes the two forms at distance two. Normalize to the displayed form. Only the two ordered labels on the endpoint pair remain undecided. Keep the first five and last five vertices, counting overlaps only once. Trying the five possible pairs leaves exactly the displayed labels. Distances 8 and 9 are tested individually. From distance 10 on there is no overlap and no pair crossing between the two retained groups is consecutive. Thus the test depends only on d modulo three, and 10, 11, 12 suffice.

For a cycle of length n ≥ 9 every set of n−1 consecutive vertices gives such a path. The overlapping paths again agree on the form. In the displayed form, sampling position 2 before position 0 gives label 1. Reading that same entry in the path from position 2 around to position 0 gives forward distance n−2, so n−2 is congruent to 1 modulo three.

The program also extends the shorter paths to cycles by closing the endpoints. No table passes the first tests for n=8. For n=7 there are two tables exchanged by simultaneous reversal of the vertex list and red signs. One has label 1 for j−i equal to 1 or 3 modulo seven, label 2 for j−i equal to 6 modulo seven, and label 3 otherwise. Apply the simultaneous return test to that table with only (0,1), (2,2), (5,1). The thirteen-probe test uses the high control rule for every red target in the table. Propagation alone gives a contradiction.
