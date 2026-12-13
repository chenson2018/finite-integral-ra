# Opposite neighbours of a reciprocal pair

Choose a blue direction <. Write [P,Q] for the ordered comparison
sampling P first. A hit means this entry is red. The high probe H and
the low probe L are reciprocal if each hits the other. Such a pair
[exists](../alignment/crossing.md) by the [successive crossings
theorem](../palette/README.md). Joint red contacts allow arbitrary
couplings of two probes, and include hits in either order. A joint
triangle only requires pairwise joint red contacts, using separate
couplings if necessary.

**Dichotomy.** Either some reciprocal pair lies in a joint triangle
of end probes, or the following statements hold for every reciprocal
pair H,L.

* H hits every low probe with which it has a joint red contact.
  These low probes form an independent set for joint red contacts.
* There are a set U belonging to H and a finite low test F such that
  the set of all ordinary points passing F with a red neighbour in U
  is independent for red edges. In particular they form a chain under
  the blue order.
* The dual assertions hold with H and L exchanged.

A low test requires the point to be below or red to each test member.
The independence conclusion concerns the whole union of the
neighbourhoods on that region.

## Marks at returns

Assume first only that this particular pair H,L lies in no joint
triangle of end probes. Let M be any low probe jointly red to H and
take a return h < w < m over that contact, with middle marginal W.
Use +1,−1 for red and +2,−2 for <,>. We claim

    [L,W] = −2,    [H,W] = +2.

A red mark r at L would give a high conditional companion K at L of
sign r with [K,W] = −2 by the [return-sign rule](../alignment/README.md).
Thus K hits H by the joint side h < w, while K is jointly red to L,
a contradiction. Mark +2 would mean L hits M by the joint side w < m.
Again this gives a triangle, or an impossible self-hit if M = L.
Hence [L,W] = −2.

A red mark r at H would give a low conditional companion N of sign
r at H with [N,W] = +2. Then N hits L, since the only possible blue
comparison from N to L would give L < N < W < L in the ordered samples
N,L,W. This contradicts the same hypothesis. Mark −2 at H would give
a self-hit, so [H,W] = +2 and H hits M. Reversing blue exchanges the
ends.

## An additional sign

Fix a return with middle T over the ordered hit from H to L.
If M misses H, then

    [M,T] = [H,M].

Here is a finite verification. Reverse red to make [H,L] positive,
and put d = [L,H], s = [H,M]. Give H,L,M,T the indices 0,1,2,3.
Take a return over the ordered hit from H to M with middle 4.

In [incident.py](incident.py) each entry of `options` lists enough
conditional companions for the two signs d,s. Options 2i and 2i+1
for i below 3 choose the positive and negative companions of the
initial probe i. Options 6+2k and 7+2k make the same choices at the
companion introduced by option k. Each companion comes with its
own mixed return.

The checker applies the [sampling rules](../alignment/README.md),
including the conditional return-sign rule. For every end probe
other than H,L we impose a necessary consequence of the absence of
a joint triangle through H,L. The probe has no joint contact to at
least one of H,L. A miss in both sampling orders is necessary for
this noncontact. A prescribed joint contact in a return rules the
noncontact out completely. The helper `misses` lists these clauses,
using a single empty clause for an impossible alternative. Taking
all pairwise disjunctions imposes the disjunction of the two
alternatives. The last clause denies the displayed equality.

Run `python3 -B incident.py` with Python 3.10 or later. The checker
regenerates each formula and replays the [certificate](incident.json)
using [unit propagation](../alignment/aligned.py). The output gives
d, s and the counts of total clauses, selected clauses and intermediate
deductions.

    1 1 7194 28 18
    1 -1 7194 40 30
    -1 1 62832 429 233
    -1 -1 7194 40 30

## Independence

Now suppose no reciprocal pair lies in a joint triangle of end
probes. Let M,N be low probes jointly red to H. If either hits H,
there is no joint red contact between them since H hits both.
Otherwise their marks at T are [H,M] and [H,N]. If M,N had a joint
red contact with sign r from M to N, sampling H before it would give
[H,M] = r and [H,N] = −r. Sampling T after it would require the
opposite signs at T. This proves independence.

For the ordinary assertion, otherwise for each set U belonging to H
and finite test F take a red edge between two points passing F, each
with a red neighbour in U. Use an ultrafilter on these choices
containing all refinements of U and enlargements of F. The two
neighbours have marginal H and the two endpoints have low marginals
M,N. Projecting onto the three red edges contradicts independence.

## Finitely many reciprocal components

Still assume no reciprocal pair lies in a joint triangle of end
probes. Form the bipartite graph on high and low probes with the
reciprocal pairs as edges, omitting isolated vertices. **This graph
has at most six components. Each is complete bipartite, with both
parts clopen in their respective end spaces.** Across different
components there are no joint red contacts between opposite ends.
Indeed such a contact would give both hits by the dichotomy.

Fix a reciprocal pair H,L and a return with middle W over this
contact. The high neighbours G of L in the graph are exactly the
high probes with [G,W] = +2. This mark forces G to hit L by the side
w < l, and L hits G back. Conversely, for a neighbour G, mark −2
would force G to hit H, giving a joint triangle through H,L. A red
mark r would give a low conditional companion N of G in sign r with
[N,W] = +2. Then N hits L, giving a joint triangle through G,L.
This proves the characterization. Dually the low neighbours J of H
are precisely those with [J,W] = −2. Each mark test is clopen, since
it asks for membership of a fixed set of ordinary points in the probe.

Every such G and J are reciprocal. A blue entry in either order
would have to place J below G, contradicting G < W < J by sampling
W last. Thus the two neighbourhoods are joined completely. Applying
this argument at every edge shortens any path of length three to
a single edge between its endpoints, proving the assertion about
components.

### Three pairs cannot be separated by blue comparisons

Suppose we have three reciprocal pairs such that all ordered
comparisons between different pairs are blue. In each pair the two
red signs are converse. Indeed take a return at a different pair.
Both members of our pair have red marks at that middle, since either
blue mark forces a hit at one endpoint of the return. Sampling
the middle last in both orders of our pair proves the assertion
by cyclicity.

After reordering the pairs and possibly reversing red, the signs
from high to low are 1,1,d for d in {1,−1}. In
[components.py](components.py) let the high and low probes of
pair a be 2a and 2a+1 respectively, for a = 0,1,2. Give the first
two pairs returns with middles 6,7. Choose positive conditional
companions 8,10 after low probes 1,3 respectively, with middles
9,11. Use the same clauses as in the additional sign check above,
requiring each companion to lack a joint contact with at least one
member of each reciprocal pair. Both cases give a contradiction.
Run `python3 -B components.py` to check the
[certificate](components.json). The output gives d and the three
clause counts.

    1 16246 184 113
    -1 16246 158 108

### A first bound

Fix one component and W as above, and select one reciprocal pair G,J
from each of any finite list of other components. Record their marks
at W, with the following refinements.

* A high G has either a red mark, or mark −2. In the second case
  also record its red sign to H.
* A low J has either a red mark, or mark +2. In the second case
  also record its red sign to L.

There are four records at each end. At most fourteen pairs of
records occur since two red marks must be opposite by cyclicity.
Two probes on the same end with the same record have no joint red
contact. They have a common red sign to a fixed column, so sampling
that column last excludes such a contact. Thus three selected pairs
with the same pair of records would have all comparisons between
pairs blue, which we just excluded. This gives at most 28 further
components.

### Four components force hits on both sides

In fact, choose representatives Hᵢ,Lᵢ from four different components.
**On either end, among any three of the representatives some ordered
comparison is red.** To prove this, suppose the high representatives
with indices 1,2,3 miss one another in both orders. Number the probes
of pair i as 2i,2i+1. By permuting these three pairs and reversing
red we can arrange their high-to-low signs to be d,1,1.

In [four.py](four.py) give each pair a return with middle 8+i.
A zero in the sign field means we impose no particular sign on
the joint red comparison of the endpoints. We still require their
two ordered comparisons to be red. Each option 2i or 2i+1 selects a
positive or negative conditional companion at probe i, with its own
return. As before, a companion cannot have joint red contacts with
both endpoints of a reciprocal pair. All mixed comparisons between
the original pairs are blue. These requirements conflict in both
cases, proving the claim. Run `python3 -B four.py` for the two
[certificate](four.json) checks.

    1 53165 1709 1849
    -1 96029 1700 1654

### Excluding seven components

Take seven pairs from different components. On each end separately
consider all hits between the seven representatives. Each probe
receives at most four hits. Three of the same sign would come from
probes with no hits amongst themselves, by sampling the target last.
Similarly no probe sends more than four hits, sampling it first to
exclude three targets of the same sign.

Let a be the minimum number of incoming hits, taken over both ends.
After exchanging the ends and renumbering pairs we may assume the
minimum occurs at H₀. Take a return at H₀,L₀ with middle W₀. Every
other high representative missing H₀ has a red mark at W₀. Neither
sign occurs on more than two of these probes. Thus 2 ≤ a ≤ 4.

Let b count the positive hits among the a hits on H₀. Let c count
the positive marks among the 6−a high representatives missing H₀.
Both b and a−b are at most two, and so are c and 6−a−c. Reversing
red replaces (b,c) by (a−b,6−a−c). Thus the following six cases
suffice.

In [limited.py](limited.py), number Hᵢ,Lᵢ as 2i,2i+1, and their
return middle as 14+i. Order the other six pairs first by hitting
H₀ before missing it and then within each group by the specified
positive sign before the negative one. Impose these signs and
the degree and triple conditions above. The minimum bound requires
a hitter in every selection of 7−a possible sources. The upper
bounds require a miss in every selection of five possible sources
or targets. The helper `base` supplies the same sampling rules as
before. The first `extra` probes among 0 through 13 have both
conditional companions, each with a return and the same exclusion
of joint contacts to both ends of a reciprocal pair.

Run `python3 -B limited.py` to check the
[certificate](limited.json.gz). The first five columns give the
number of pairs, a,b,c and `extra`. The last three give the same
counts as before.

    7 2 0 2 6 796490 3587 2884
    7 2 1 2 0 82634 1915 1812
    7 3 2 1 6 796616 5484 5113
    7 3 2 2 8 1296776 7301 7125
    7 4 2 1 0 82830 3609 8184
    7 4 2 2 0 82830 67 28

The last test uses the [two watched literals replay
routine](../matching/octahedron.py). As in the earlier tests,
the selected clauses and extra deductions are untrusted.
Only necessary clauses generated from the probe rules can enter the
initial formula. All deductions require a conflict by unit propagation
under their negations, ending with a conflict without assumptions.

## Removing the reciprocal components

Retain the hypothesis of no joint triangle on a reciprocal pair.
Suppose also that no end probe has reciprocal partners with different
unsigned supports. The unsigned support of P consists of the ordinary
points x with [x,P] red. Since each component is complete bipartite,
the probes on each side of a component have the same support. Probes
on the same end in different components have different supports, as
a reciprocal partner of one hits it and misses the other.

Call a probe residual if it is at either end and has no reciprocal
partner. The following restrictions hold.

* Residual probes form a clopen subset at each end. Starting with one,
  every mixed hit and every conditional companion on the opposite end
  leads to another residual probe.
* Consequently either both ends have residual probes, or there are
  four, five or six components and they contain all end probes.

For the first assertion use the finite union of the clopen component
parts. A residual probe cannot hit a reciprocal probe at the opposite
end, since the latter would hit back by the dichotomy. Suppose that a
conditional companion at a residual probe X lies in a component. On a
generic set of first samples x from X, the chosen conditional targets
at x are themselves in that component. Indeed the test for that part
is membership of one fixed set, which belongs to the marginal exactly
when generically it belongs to the conditional target. Then x hits a
fixed representative of that part by equality of unsigned supports.
This would give a mixed hit from X to the representative. This proves
closure. Companions of either sign exist, so the residual sets are
either both empty or both nonempty. In the nonempty case, the
`opposite`, `plus` and `minus` tests of the
[crossing theorem](../alignment/crossing.md) still apply within the
residual sets since the probes added at the two ends are conditional
companions.

### If every probe has a reciprocal partner

Now suppose both residual sets are empty, and number the components
from 1 to n. Write A(x) for the indices of high supports containing
the ordinary point x, and B(x) for the low indices. Both are nonempty
by availability of extreme neighbours.

They are disjoint. Fix H in the high part of component i. Conditional
companions of both signs after H lie in the low part of i, since
joint mixed contacts between different components are impossible.
If x hits both parts of i it sees H and both companions in red.
Sampling x before each of the two joint pairs forces opposite signs
on its fixed comparison to H, a contradiction.

Fix a representative of each high part. At any ordinary x whose
list of labels to these representatives also occurs at a different
point y, at least two high indices are absent from A(x). Indeed
x,y are blue to one another since they share a signed red target.
Choose a red path x → z → y. Then z misses every representative
hit by x, since a red triangle on both edges would force opposite
signs at x and y to that representative. If at most one index i
were absent we would have A(z) = {i}. Choose a cyclic completion
z → t → x. The high target of t in the sign from t to x must be
missed by x, so t hits part i. But z has high targets of both signs
in part i. One receives the same sign from z as t, so t misses
that target, a contradiction.

This restriction applies to the generic rows of all nonprincipal
probes. The [ordered triangle theorem](../ordered_triangle.md)
supplies a high probe with two high hits in distinct components,
since probes in a single part have no joint red contact. Thus
n ≥ 4, giving the asserted range together with the six-component
bound. The repeated-row restriction holds dually for the low end.

### Ordinary chains if all probes participate

Still assume no reciprocal pair has a common joint red neighbour
and every probe has a reciprocal partner. The following consequence
does not require equality of unsigned supports. For each component
we can construct an increasing high chain and a decreasing low chain,
with all of the following properties at once.

* On opposite ends all pairs within one component are red. Between
  different components every low point is below every high point.
* Within each component one may prescribe either red sign on every
  edge of any given countable bipartite forest between the two sets
  of points. The other cross pairs remain red, with unspecified signs.
* Any finite test can be required at each step of the construction.

To be precise, enumerate the vertices of each forest in an order in
which each vertex has at most one earlier neighbour. Root each tree
and successively add a yet unlisted vertex together with its missing
ancestors in order from the root. Add isolated vertices if needed
to obtain two infinite parts. The chain directions refer to this
enumeration. Interleave the enumerations of the finitely many
components.

For each component i fix a return middle Wᵢ over one of its pairs.
On ordinary high samples use the test [x,Wᵢ] = +2 to indicate
component i, and on low samples use −2. On sufficiently high and
low regions these tests give unambiguous partitions and all the
stated cross comparisons hold except for the signs. Indeed, any
counterexamples persisting over arbitrary finite tests would give
limiting probes with the prescribed marks. Opposite ends in the same
component have the two separating marks, which exclude the low
point being below the high one by sampling Wᵢ last. The
[uncovered test](../../Extremes.lean) excludes equality and the
other blue direction. Across components a red pair would give a
forbidden joint contact.

Now at each step choose an ordinary sample on the prescribed end
and in the indicated part. If it must receive a specified sign from
a previous vertex, use the extreme neighbour property at that vertex
to get the required sign. This automatically puts the sample in
the correct component by the cross comparisons. Otherwise sample
any probe in the required part. Include all preceding points and
the fixed partition test in the current finite test. Each part on
either end can be taken independent, since a red edge on arbitrarily
late tests would give a joint red contact within that part. The chain
orders follow.
