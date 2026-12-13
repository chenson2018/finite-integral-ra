# Uniform signs from a separated partner at the blue-mark endpoint

Let H high and L low be reciprocal but not separated. Take a mixed
return H,W,L. Exchange ends and name the signs as in
[transfer](transfer.md), so

    [H,L] = +,    [L,H] = −,    [H,W] = −,    [L,W] = >.

Suppose some high K separated from L by V has a joint red comparison
with H. Let N be any negative conditional low companion at H and P any
positive conditional high companion at L. On their conditional contacts
take returns H,S,N and P,T,L. Then **each displayed arrow holds with
uniform positive sign**.

    H → L,    L → K → H,    L → N → H,    L → P → H.

That is, one can take a set in each probe so every indicated comparison
between ordinary samples has positive sign. The following marks and
other ordered comparisons are also forced.

    [K,W] = >,    [H,V] = >,    [H,S] = <,    [N,S] = >
    [K,P] = <,    [P,K] = <,    [K,N] = >,    [N,K] = <

In particular H is separated from N. No chromatic assumption is needed.

Consequently, if H,L have no positive rectangle, every separated
high partner of L is uniformly blue to H. Indeed no joint red edge
means that some sets in the two probes have no red pairs across
them, by extending the product filter restricted to red pairs.

## Proof

The finite tests below first exclude a joint positive comparison
from H to K, so the given joint sign is negative. They then force
the displayed marks and comparisons, and positive ordered comparisons
along all arrows with negative comparisons in reverse order.

For each arrow X → Y separately the final tests exclude a nonprincipal
probe Z with joint positive comparisons X → Z and Z → Y. This gives
the asserted positive rectangle by the
[nonuniform path argument](../../UniformRed.lean). Here it works
also for two probes at the same end. The probes X,Y are distinct
since [X,Y] is red and all diagonal entries are blue. Thus we can
take disjoint sets in X,Y. If they have no positive rectangle, a
coupling on nonpositive comparisons exists by the ultrafilter lemma.
Equality is excluded by the disjoint sets, and every other such
label admits a positive two-step path. The resulting middle marginal
cannot be principal. A fixed ordinary middle would also give a
positive two-step path on the positive ordered pair, contrary to
cyclicity. This proves the claim. Intersect the sets in each probe
for its finitely many arrows.

## Verification

Run `python3 -B contact.py` with standard Python. The
[checker](contact.py) regenerates the clauses and checks the
[certificate](contact.json.gz) by [unit propagation](../matching/octahedron.py).
The counts are generated, selected and additional clauses.

    wrong 11029 7 3
    table 116586 977 473
    HL 22427 311 141
    KH 22427 218 133
    LK 22427 342 174
    NH 54683 383 142
    LN 54683 401 132
    PH 69675 841 428
    LP 69675 738 357

Number H,L,W,K,V,N,S,P,T from 0 through 8. Sample K,L,V in
order to obtain the two joint blue sides of the return with middle
V. Exclude every probe column separating H,L. The first test takes
the wrong joint sign from H to K. The second denies the table and
ordered entries on the arrows, taking both signs of companions
across the ends at N and P. For each arrow the corresponding test
adds Z with the indicated joint contacts. The entry in `PATHS`
gives the two endpoints, the probes receiving both signs of
additional companions and the return middles used for ordinary
witnesses. Each additional companion has its own return middle.

Use the [sampling rules](../alignment/crossing.md), including
overlap on probe rows. For each chosen middle take ordinary
witnesses on both joint blue sides for all four pairs of red
signs, as in the [active probe checks](active.md).
