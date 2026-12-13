# Ordered comparisons among separators

A separator W of a high probe H and a low probe L satisfies [H,W] = <
and [L,W] = >. Brackets mean sampling the first probe before the second.
By the end conditions W is free and reaches neither end.

**Theorem.** Suppose [H,L] and [L,H] are opposite red signs.
For any two separators W,V of H,L, both [W,V] and [V,W] are blue.
The theorem concerns independent ordered sampling. It makes no
assertion about arbitrary coupled samples from W,V.

Reverse red to arrange [H,L] = +. If there is an ordered red
comparison, name its source W and target V. If it is negative,
exchange H and L and reverse both blue and red. Thus we need
exclude only [W,V] = +.

## A uniformity consequence of a common hit

This observation uses only one separator W. Suppose [W,W] = <.
For every low J with [J,W] = > we have [W,J] red by the triangle
W,J,W. If also [W,H] is red, write d for that sign. Then **there
is a set in H and a finite low test F such that every member of
the set sends d to every point y low over F with [y,W] = >**.

Indeed for any such low probe J the
[red rectangle argument](bridge.md) gives only red joint comparisons
from H to J. Sample W before a joint pair. Since both comparisons
from W are red, the joint sign must be d. If the claimed uniformity
failed, take an ultrafilter on pairs x,y of wrong label imposing
all H-tests on x, all low tests on y and the displayed mark on y.
Its marginals H,J contradict the joint sign just proved. Taking
J = L shows d = + in our normalization. The dual argument applies
for [W,W] = > and [W,L] red.

If [W,W] = < and [W,H] is blue, [W,H] = <. Then [W,V] = < for
every separator V by the theorem and the triangle W,H,V.
Dually if [W,W] = > and [W,L] is blue, [W,V] = > for every V.

## Finite proof of the theorem

Use the [sampling rules](../alignment/crossing.md). The initial
columns 0,1,2,3 are H,L,W,V. The initial two triples in
`returns` are H,W,L and H,V,L in increasing blue order, stored as
first, last, middle. Their blue sides have joint realizations by
the prescribed ordered labels. In `children` the two ordered hits
between H,L may be treated as conditional choices using a constant
target on a set in the source probe.

Each entry (i,d,b) of `choices` adds two columns. At an ordinary
sample p of probe i choose a target probe at end b on the
d-neighbours of p. Here b = 2 means high and b = −2 means low.
Sample an ordinary q from that target and choose a middle t
by the witness axiom, with

    q < t < p   for b = 2,
    p < t < q   for b = −2.

Append the marginals of q,t in order. Thus the ordered choice of
probes gives a joint signed comparison from i to the target
marginal and two joint blue sides. There are now 34 columns.

Each middle marginal is free since a fixed point cannot lie above
a generic high point or below a generic low point. It cannot
reach the end opposite b by [extreme order](../../Extremes.lean)
applied to q,t. If i reaches the opposite end then t cannot reach
b either, by the same argument applied to t,p. For the six choices
at W,V we allow t to reach b. The Boolean `far` on each such
column records exactly this possibility. If true, all entries into
the column obey the end restriction.

### Signs at a middle

For a middle T that does not reach end b, if an ordinary point
sees T and an end-b target K by the same red sign d, then
[K,T] = −b. Indeed the signed neighbourhood of the point is
linearly blue ordered. Take a finite test at b failed by T and
use [signedBound](../../MiddleBounds.lean) at that point and
sign. Generic K samples are past its threshold, hence beyond
generic T samples towards b.

Sampling the ordinary point on a row gives the rule for two
ordered entries. It also applies if K is the marginal of a
conditional target in sign d at that row. At each ordinary
sample the rule puts the chosen target on the indicated side
of the fixed column T, and this property passes to its marginal.
In `marks` a possibly extreme target requires its Boolean to be
true, and a middle possibly at b requires its Boolean to be false
when testing in direction b.

### Keeping the actual targets

Choose ordinary x,y from W,V with x to y positive. Keep the
actual choices at x and y for the first six entries of `choices`.
For each append the target and middle probes with p fixed to x
or y, giving twelve more columns. For p fixed the middle cannot
reach b because of its blue comparison with p. It is free and
cannot reach the opposite end for the same reasons as before.

On the original 34 columns, x,y and all twelve new probes
can be required to have the rows of their respective marginals.
This is the [marginal argument](hit.md). For each original column
D the set of ordinary points with the prescribed label to D
belongs to the marginal, so at generic p it belongs to the
actual probe chosen at p. There are only finitely many such
tests at x and at y, compatible with their ordered comparison.
Impose the labels from p to its actual target and middle, and
the joint blue comparison between them.

### Witnesses and replay

For each integer 8r + 4a + 2b + c in `witnesses`, with a,b,c bits,
take triple r from `returns` starting at zero. Sample the first
endpoint if a = 0 or last endpoint if a = 1 jointly with the
middle, with their rows to all 46 columns. Choose an ordinary
witness receiving signs b,c from the endpoint and middle
respectively, with bit zero for positive and one for negative.
These demands are legal on a blue side. Use separate samples
for each witness.

The [checker](repeated.py) imposes ordered triangles including
repetitions. The function `last` imposes triangles with a column
sampled after a prescribed pair. The function `joint` additionally
allows a row sampled before the pair. Run `python3 -B repeated.py`
with the standard library and assertions enabled. It regenerates
the clauses and checks the [certificate](repeated.json) by
[unit propagation](../alignment/aligned.py). The counts give
generated clauses, retained clauses and checked deductions.

    1265096 12364 7105
