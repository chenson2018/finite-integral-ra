# Either a second ordering, or compulsory mixed reciprocity

Use the [ordered high triangle](../ordered_triangle.md). Here 1 and −1
are the red signs and 2 and −2 denote < and >. Say P and Q are
reciprocal if both ordered comparisons are red, allowing either sign.

A low companion at a high P in sign a is a marginal obtained by taking
a sample p from P, then sampling any low probe concentrated on ordinary
points receiving sign a from p. This low probe can depend on p. Such
a companion always exists. If [P,L] = a for a fixed low probe L, we can
also take L itself for this companion.

Take high X,Y,Z with [X,Y] = [Y,Z] = d and [X,Z] = −d. We prove two
implications.

* Suppose there are no reciprocal high probes sharing an ordered
  high target. Then **some** P among X,Y,Z has a sign a such that
  every low companion in sign a at P is reciprocal with P.
* If no three high probes admit two different sampling orders giving
  all red labels, the choice (P,a) in this conclusion can be made
  among (X,−d), (Y,−d), (Z,d), (Z,−d).

Indeed, a reciprocal high pair with a common ordered high target
gives two orders by swapping the first two probes, and with a common
ordered high hitter by swapping the last two. The low probes carry
no hypothesis whatsoever.

For the resulting (P,a), in particular every low L with [P,L] = a
hits P. More generally, for a generic ordinary p of P, **every**
low target of p in sign a hits P. Otherwise choose a missing target
as the conditional probe on the generic set of such p. Its marginal
would miss P by taking P last, a contradiction. Thus at generic p,
all sufficiently early ordinary neighbours in sign a lie in the
support of P. Otherwise there is a low ultrafilter on neighbours
missing that support by the [signed threshold](../../TailIteration.lean).

## More precise choices

Call a position (P,a) **forced** if every low companion there is
reciprocal with P. Write X+, X− for the positions (X,d), (X,−d)
and likewise at Y and Z. Each set in the following lists contains
a forced position.

With no reciprocal high pair sharing an ordered high target, we get

| [Z,X] | Sets |
|---|---|
| d | {X−,Y−,Z+,Z−} |
| −d | {x,Y−,Z+,Z−} for x in {X+,X−} |
| blue | {X+,X−,Y+,Z−} |

With no second ordering we get

| [Z,X] | Sets |
|---|---|
| d | {X−,Y−,Z+,Z−} |
| −d | {Y−,Z+,Z−} |
| blue | {x,Y−,y} for x in {X+,X−} and y in {Y+,Z+,Z−} |
| blue | {X+,X−,Y+,Z−}, {X+,Y+,Z+,Z−}, {X−,Y+,Z+,Z−} |

In particular if [Z,X] is blue, at least two positions are forced.
If in addition [Z,X] is blue in **every** ordered high triangle,
we get the following six sets too.

    {X+,X−}, {X+,Y−}, {X−,Y+}, {X−,Y−}, {X−,Z−}, {X+,Z+,Z−}

There is also an elementary one-way implication. For high probes
P,Q with [P,Q] = d and [Q,P] blue, every low companion L of P
in sign −d satisfies [P,L] red. Take a middle W at this return.
Then [P,W] cannot be −2 by the diagonal miss at P. Mark d would
force Q to have mark −2 and hit P. Mark −d forces L to have
mark 2 and hit L. Thus [P,W] = 2, implying [P,L] red. If P has
such one-way arrows of **both** signs, the same argument works
for every joint red low contact L of P. In that case use the two
ordered high targets to exclude both red marks. This applies to
X when there is no second ordering and [Z,X] is blue.

## Verification

Run `python3 -B forced.py` with `python-sat`. The checker uses
Glucose 4.2 directly. Its output is

    both 1 1 excluded
    both -1 1 excluded
    both 2 9 excluded
    both None 6 excluded
    targets 1 1 excluded
    targets -1 2 excluded
    targets 2 1 excluded

Reverse red so d = 1, and number X,Y,Z as 0,1,2. In each query,
assuming the claim about that set of positions fails, choose a
nonreciprocal low companion at each listed position. At unlisted
positions take arbitrary low companions. These six probes are
the primaries. A gate imposes nonreciprocity at a position when
the query lists it. In the tests labelled `both` forbid a reciprocal
high pair with any common ordered high target or hitter. In the tests
labelled `targets` forbid only common ordered high targets of
reciprocal pairs. For reverse label `None` impose a blue comparison
from last to first in all ordered high triangles in the table.

From each primary probe take a conditional high companion of each
sign. At both high companions of the negative companion of Y take
also both signs of low companions. There is no requirement that
these additional parent-child pairs be nonreciprocal. For each
parent and child choose a return h < w < l between the high and
low samples. Use the resulting middle marginal as an additional
probe. The total is 47 probes.

All other tests are [the mixed return rules](README.md). Variable
`e` gives the ordered labels. Compare ordered triples and each
joint pair with a probe sampled before or after it, including repeated
probes. At a middle column a red mark a forces the high targets
of sign a to have mark −2 and the low targets to have mark 2,
including all signed conditional children. This applies separately
to every chosen middle. Each query is excluded.

## A sequence with a common sign

Here assume the ordinary base is countable. Suppose there is no
reciprocal high pair with a common ordered high target. Then there
is an increasing blue chain p₀,p₁,… high over every fixed finite
test eventually, and **one fixed sign a**, with the following
properties. Denote by N(p,a) the points receiving sign a from p.

* Every free ultrafilter on this sequence gives a high probe P
  with the same signed column on all ordinary points. Write H for
  the common unsigned support. For every such P, all low companions
  in sign a are reciprocal with P.
* For all sufficiently large i an initial segment of N(pᵢ,a)
  is contained in H. Here an initial segment contains everything
  below some point of that line.
* Every infinite subsequence contains a finite set F of terms such
  that, for all sufficiently late p in the subsequence, an initial
  segment of N(p,a) is covered by the red neighbourhoods of F.

The thresholds in the last two assertions can depend on the term.
In particular the third assertion applies repeatedly to tails, giving
arbitrarily many disjoint finite sets which all work at every sufficiently
late term.

To prove this, choose an ordered triangle X,Y,Z as above. Construct
three sequences of ordinary samples, one from each probe. At step n
test the incoming labels from the first n ordinary points in a fixed
enumeration and from all earlier samples. Require also the ordered
labels to the three probes. These are finitely many generic conditions.
The diagonal comparison gives increasing blue chains, and testing
each ordinary point gives the asserted common column for all free
limits of each sequence. **Any** independent choices of free limits
on the three sequences still give the same ordered triangle. Indeed
the labels from each sample to every later term of a given sequence
are the labels it has to that original probe.

One of the three sequences must have the property that every free
limit satisfies the compulsory reciprocity conclusion for at least
one allowed sign. Otherwise choose a failing limit on each sequence,
contradicting the finite check. When there are two candidate signs,
either the first works at every free limit or some free ultrafilter
P fails it. In the latter case there is a conditional choice Kᵢ of
low targets of the first sign at each pᵢ whose marginal L is
nonreciprocal with P. Thin the sequence so this failure persists
at *every* free limit with the restricted conditional choices.

* If L misses P, then for P-many i, Kᵢ avoids H. Keep these indices.
  Any new marginal avoids H and thus misses every new free limit.
* If P misses L, then for P-many i the set of j with pᵢ missing Kⱼ
  belongs to P. Choose increasingly many such i, always inside those
  sets for all previous indices. Thus every earlier term misses each
  later chosen low target. Every free limit then misses its new
  marginal.

All new free limits consequently work for the other sign. This
gives the first assertion. If infinitely many terms failed the
second assertion, take a free limit on them. At each such term
there is a low target of sign a avoiding H by the signed threshold
lemma. The marginal misses the free limit, which is impossible.

Finally suppose a subsequence violated the last assertion.
Inductively pick a still later term p for which arbitrarily early
points of N(p,a) miss all the already chosen terms. Take a low
target of sign a at p missing all those terms. A free limit on
these choices misses its low marginal by the same earlier-term
argument, again impossible.
