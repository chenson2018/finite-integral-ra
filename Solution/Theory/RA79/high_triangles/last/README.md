# A high red triangle with its third vertex sampled last

**Theorem.** Choose either blue direction as <. At least one of the
following holds in a nonempty representation of 79₈₃.

1. Some high region has a proper four-colouring of its red edges.
2. There is a fixed high probe H whose support contains a red edge
   in every high region.

The second assertion gives simultaneous high red triangles. After a
red edge in the support has been chosen, the third point can be sampled
from H, even over a new finite test depending on that edge.

We use the [three-hitter theorem](../../three_hits/README.md) and one
further finite check. Run this from the repository root with standard
Python 3.

    python3 -B Solution/Theory/RA79/high_triangles/last/ordered.py

The columns after the case parameters count clauses and conflicting
leaves of an exhaustive search.

    fork 7210 42
    cycle 14524 1
    row 1 1 3287 1
    row 1 -1 3287 5
    row 2 1 3287 2
    row 2 -1 3287 4

## Assumptions and sampling

Suppose both conclusions fail. By a high region we mean the points
above or red to every member of a finite test. Thus every high region
needs at least five colours, and for each high probe H there is a
high region on which its support is independent. The test may depend
on H. Independence throughout refers to red edges.

Write C_H(x) for the eventual label from an ordinary point x to a
sample of H. A probe is an ultrafilter, high if it contains every
high region. The ordered entry [P,H] is the generic value of C_H at P.
A hit is a red entry, either sign 1 or 2. Write H also for its support,
the ordinary points hitting H. Use 3 for < and 4 for >. Each high
column uses only 1,2,3, and each high diagonal entry is 3 since three
successive samples cannot have a constant red label.

A joint red pair is an ultrafilter on actual red edges with the
given marginals. Each ordered hit gives such a pair. If two high
probes form a joint red pair, they cannot hit a common high probe H.
Indeed their samples would be a red edge arbitrarily high inside H.
In particular if P hits Q then no high probe hits both P and Q,
since it and P would be a joint red pair hitting Q.

We will use two simple sampling conventions.

* Any fixed finite pattern of points occurring over every finite
  test has a joint ultrafilter with all marginals high. Take the
  ultrafilter on choices containing all enlargements of each test.
  In particular any finite list of forbidden patterns on ordinary
  points can be excluded on one high region if each such joint
  configuration is impossible. The patterns used below involve
  ordinary labels to fixed probes and actual edges.
* When two marginals occur as a joint pair, an extra probe can be
  sampled before the pair or after the pair. If all three labels
  are red they must cycle. For instance if X sends to Y by sign d
  jointly and P hits both, then [P,X] = d and [P,Y] = 3−d.

## Returns from each high probe

Fix H. It has an incoming hit by [incoming](../../ThreeHits.lean).
Choose an ordinary p in H in a high region on which H is independent.
For generic h from H take h < w < p, and write W for the middle
marginal. It cannot be principal, since h cannot lie below a fixed
point generically. For any probe P write m(P) = [P,W], its **mark**.
Consider the three sets of ordinary points

    A = {x : W < x},    B = {x : x < W},    D = {x : x is red to W}.

Here and below comparisons to W mean eventual labels. We have A ⊆ H,
since otherwise x < h < w < x. Above p the points outside H are in
D by the same argument and the exclusion of p < x < w < p. After
testing p, the points in B must be red to p. Each of D and the red
neighbourhood of p needs at most two colours, by splitting the signs.

In fact, for any fixed q in H, arbitrarily high points outside H see
q by each red sign. Otherwise repeat this return with q in place
of p. On a sufficiently high region H takes one colour, the points
outside H above q take two, and the remaining points red to q take
only one. Hence every q in H sees W in blue. Indeed, if C_W(q) = d
is red, every high probe K with C_K(q) = d has m(K) = 4, by
[aboveMiddle](../../MiddleColour.lean) using W < p. Such K then
concentrates on A ⊆ H, contradicting the existence of arbitrarily
high d-neighbours outside H.

Consequently A agrees with H on a sufficiently high region. There
each x in H is above p by independence and the test at p, so W < x.
There are red pairs in B over every test, or A,B,D would require at
most four colours altogether on a high region. Choose a simultaneous
high red pair U,V in B with U sending to V by sign 1.

The following rules hold for all high probes.

1. m(P) = 4 exactly when P hits H.
2. If m(P) = 4 and m(Q) = 3, then P hits Q. Otherwise sampling
   P,Q,W in order gives a blue cycle. In particular each hitter P of
   H satisfies [P,U] = 1 and [P,V] = 2 by the joint pair.
3. If m(P) = d is red, every target K with [P,K] = d has m(K) = 4,
   again by aboveMiddle. More generally there is a high Q with
   m(Q) = 4 and a joint edge of sign d from P to Q. For generic x
   from P choose a high probe K with C_K(x) = d, possible by
   [extreme](../../Returns.lean). Every such choice has m(K) = 4.
   Sampling x and then its chosen K yields the required marginal Q.

Call a high probe **active** if it hits any high probe. Otherwise call
it a sink. Rule 2 supplies every active probe with two ordered targets
of opposite signs that form a joint red pair. No restriction on
the cardinalities of the supports or of the probe families is used.

## Ordered hits and their classes

We give the details of the finite checks below. They show that we
have either two probes hitting all supports, or a directed ordered
cycle of three probes hitting all supports. In the first case choose
the two probes as G₀,G₁. Each hits the other. In the second case
number the cycle G₀,G₁,G₂ so Gᵢ hits Gᵢ₊₁. Use indices modulo the
number of probes. In both cases each high probe has a unique **input**
i, meaning it is hit by Gᵢ₋₁. Uniqueness follows since no jointly
red pair hits a common target. Gᵢ itself has input i.

No probe hits another of its own input, since the two would have a
common hitter. In either case an active probe hits exactly one entire
other input class. Call that index its **output**. For three inputs
this follows from the row checks below, since no probe can hit two
distinct cycle members. For two inputs, suppose active P of input i
misses Q of the other input. Gᵢ hits Q and misses P. Thus a red sign
at P must lead only to probes hitting Q by
[redTargetsOfDifference](../../TailForcing.lean). P has an ordered
target of that sign, necessarily of the same input as Q, impossible.

Choose a return as above for each Gᵢ, with middle Wᵢ. Write mᵢ for
its mark. The three rules give

* mᵢ(P) = 4 exactly for probes of output i.
* mᵢ(P) = 3 only for probes of input i, since Gᵢ₋₁ has mark 4.
* Each red mᵢ forces all targets of that sign to have output i,
  including the variable choices in rule 3.

In particular two distinct marks on one probe cannot be the same red
sign. A high probe of that sign at a generic ordinary sample would
have two outputs. For each i there is a joint high red pair of input
i with both marks mᵢ equal to 3, by the pair in B above.

## The finite checks

In [ordered.py](ordered.py) each vertex denotes one high probe.
The variables hit and arrow describe the ordered hits and signs.
No distinctness of the probes is required. Each named vertex needs
a hit from one of the listed hitters. For every i hitting j,
i and j cannot hit a common target. Calling pair(i) on an active
vertex adds the two targets of signs 1,2 from rule 2 and excludes
common targets of these two.

For the tail clauses, tail(i,t,d) means that for generic x from i a
final segment of its signed d-neighbourhood belongs to the support
of t. If i misses t and j hits t but misses i, then one of the two
tails is forced. Choose p in t outside i from j and use
[tailAbove](../../TailForcing.lean) at generic x above p. Any ordered
target of the indicated sign must then hit t by the same file's
redTargetsOfTails.

The cycle check also uses coordinated returns. If i,j miss t and
some a hits t but misses i,j, put wall(i,j,t) true. For [i,j] = d
red, choose p in t outside both i,j using a. Take the return from
t to p. Generic i,j samples are above p and outside t, so red to
the middle. Cyclicity forces the signs 3−d at i and d at j.
Each gives the corresponding tail in t by the
[return-sign argument](../../three_hits/proof.md).

* **Fork.** Suppose two hitters do not suffice and there is no
  directed ordered three-cycle anywhere. Choose three hitters. Each
  has an incoming hit from another, so there is a two-cycle. Name
  them 0,1,2 with 0 and 1 hitting one another and 0 hitting 2.
  Choose 4 hit by 2 alone among them. Probe 2 misses 1 because
  0 hits both. Hence a sign at 1 must lead to targets hitting 4 by
  the tail rule. Choose such an ordered target 3. Then 1 hits 3,
  0 misses 3 since it hits 1, and 2 misses 3 since both 2 and 3
  hit 4. These are the prescribed entries. The check excludes every
  directed ordered three-cycle and uses pairs at 3,0,2.
* **Cycle.** Number a directed ordered cycle 0,1,2. If it misses
  some probe 6, choose three hitters. Each hits just one cycle member,
  so name them 3,4,5 in the corresponding order. Rotate so 3 hits 6
  and exchange red signs so [1,2] = 1. Add target 7 of sign 1 from
  2 and a pair at 0. The contradiction shows that the cycle hits
  every support.
* **Row.** Use the cycle as hitters. Let 3 be of input 0 and 4
  of input k in {1,2}. Require that 3 hits exactly one of k and 4,
  using orientation +1 when it hits k and −1 otherwise. This makes
  3 active. Use pairs at 1,3. Ruling out both orientations for both
  k proves the row assertion after rotation.

The function refute propagates unit clauses and branches on both signs
of one literal from a shortest remaining clause. Each leaf has either
an empty clause or contradictory unit clauses. A satisfying assignment
would raise an error.

## Three inputs

Write ij for an active probe type of input i and output j, and Sᵢ
for sinks of input i. When i,j,k are distinct, type ij has red mark
mₖ. An ordered target of this sign exists. Its input is j and its
output must be k. Thus type ij forces type jk. All forward types
i,i+1 occur by the cycle, and the reverse types either all occur or
all fail to occur.

A sink in Sᵢ has red marks mⱼ,mₖ of opposite signs, so mᵢ = 3.

### Forward types only

In each input i there must be a sink. Indeed the active probes of
input i all hit the same target Gᵢ₊₁ and cannot make the required
joint red pair of input i.

For each i choose a sink Xᵢ of input i. Put rᵢ = mᵢ₊₁(Xᵢ).
There is a joint edge of sign rᵢ to some active Yᵢ of output i+1,
hence of input i. Every active P of input i−1 hits both Xᵢ and Yᵢ,
so [P,Xᵢ] = rᵢ. But mᵢ₊₁(P) is red and cannot equal that sign,
since Xᵢ has no output. Thus

    mᵢ₊₁(P) = 3−rᵢ  for every such P.

On the other hand mᵢ₋₁(Xᵢ) = 3−rᵢ. Sampling Wᵢ₋₁ after the
joint pair Xᵢ,Yᵢ gives mᵢ₋₁(Yᵢ) = rᵢ by cyclicity, since the
mark at Yᵢ is red. Applying the displayed identity with i+1 in
place of i yields rᵢ = 3−rᵢ₊₁ around an odd cycle, impossible.

### All six types

For distinct i,j,k, a probe R of type ji has red mark mₖ. Every
target of that sign has output k. Hence R hits all probes of type ij
and all members of Sᵢ by the **other** sign. A joint red pair of
input i therefore cannot have a sink and a probe of type ij, or two
sinks. The same holds with j,k exchanged. Two probes of the same
active type hit a common target. Thus the required joint red pair
of input i consists of one probe of type ij and one of type ik.

Fix this pair. Every probe of output i hits both members, by signs
fixed by the orientation of the pair. Denote the signs to the two
members by σᵢⱼ and σᵢₖ = 3−σᵢⱼ respectively. For every R of type
ji the preceding paragraph shows that mₖ(R) = σᵢₖ. In particular
its entry to **every** probe of type ij is σᵢⱼ.

For P of type ij and Q of type ji, the two ordered entries are
σⱼᵢ and σᵢⱼ. Their marks at Wₖ are red and opposite by cyclicity.
Sampling P,Q,Wₖ and then considering the other order Q,P,Wₖ gives
σⱼᵢ = 3−σᵢⱼ. Consequently σᵢⱼ = σⱼₖ = σₖᵢ.

We determine the marks at a sink X of input i. Put r = mⱼ(X), so
mₖ(X) = 3−r. Choose a generic ordinary x from X with these marks.
Choose high probes U,V at x of signs r,3−r. They must have outputs
j,k respectively by rule 3. The following cases use their actual
types, which may depend on x.

* If U has type ij, its mark at Wₖ is σⱼₖ. Cyclicity at x,U,Wₖ
  forces σⱼₖ = r.
* If V has type ik, its mark at Wⱼ is σₖⱼ. Cyclicity at x,V,Wⱼ
  gives σₖⱼ = 3−r, with the same conclusion.
* Otherwise U,V have types kj,jk. In this case [U,V] = σⱼₖ,
  by the entry from type ji to type ij above with indices relabelled.
  Cyclicity at x,U,V again gives σⱼₖ = r.

It follows that every X in Sᵢ shares a red mark with every probe of
type ji, namely mₖ = σₖⱼ = σᵢₖ, and likewise with each probe of
type ki. It shares both red marks with every other member of Sᵢ.

Now give colour i to all probes of output i together with Sᵢ. No
joint red pair can be monochromatic. Two probes of output i hit
Gᵢ, and the remaining cases share a red mark. These colours depend
only on labels to the six fixed columns Gᵢ,Wᵢ. Indeed the hits on
Gᵢ give the output or indicate a sink, and then the unique mark 3
gives the sink's input. Hence the same rule properly colours some
high region. Any failure of the rule to give a colour arbitrarily
high yields a high probe with that failure, and any monochromatic
red edges arbitrarily high give a forbidden joint pair. This is a
contradiction.

## Two inputs

Use i,j for distinct indices in {0,1}. Let Cᵢ be the active probes of
input i, so Cᵢ consists of the hitters of Gⱼ. The sinks of input i
are denoted Sᵢ. There is a sink of each input, since the required red
pair in that input cannot lie entirely in Cᵢ.

For X in Sᵢ its mark mⱼ(X) = e is red. There is a joint red edge of
sign e from X to a member of Cᵢ by rule 3. As every P in Cⱼ hits
both, we obtain

    [P,X] = e   for every P in Cⱼ.

In particular two sinks of the same input with the same such mark
cannot be jointly red. Nor can a single member of Cᵢ be jointly red
to sinks of Sᵢ of both signs. Its entry from Gⱼ would have to be
opposite to both signs.

We must implement this on ordinary high points. The active classes
are determined by hits on G₀,G₁. For a sink, the pair of marks may
leave its input undetermined. Call a pair of marks **ambiguous** if
it occurs at sinks of both inputs. There is at most one ambiguous
pair. Indeed it must be either (1,2) or (2,1), since any mark 3
specifies the input. If both pairs were ambiguous then both signs e
would occur in Sᵢ for each i. By the displayed identity and rule 3,
no P in Cⱼ could have mⱼ(P) red, as it would hit a sink by that
sign. Thus every P in Cⱼ has mⱼ(P) = 3 and mᵢ(P) = 4. Sampling
such a P before W₀,W₁ excludes one blue sign for [W₀,W₁] for each
choice of j. Hence [W₀,W₁] is red, and cyclicity allows at most one
of the two pairs of red marks, a contradiction.

### A local colouring rule

Use the four colours (i,e) for i in {0,1} and e in {1,2}.
The labels to G₀,G₁,W₀,W₁ identify the ordinary points with active
profiles Cᵢ and with sink profiles, with each unambiguous sink profile
assigned its forced input. We can work on a high region where every
profile occurs at some high probe, since there are only finitely many
profiles. The colours of sink points will be (i,e) with i the assigned
input and e the mark at Wⱼ for j different from i. Each such colour
class is independent by its common red mark.

If an ambiguous pair occurs, write eᵢ for its mark at Wⱼ with j
different from i. At an ambiguous point x, exclude the choice i when
there is a red two-edge path, ignoring directions,

    x  —  y  —  z

in the region with y of profile Cᵢ and z a forced sink of input i
and mark 3−eᵢ at Wⱼ. For sufficiently high regions both choices
cannot be excluded at once. Otherwise take a simultaneous high
sample of x and both witnessing paths. The marginal of x has an
actual input i. The path for that i then gives one member of Cᵢ
jointly red to sinks in Sᵢ of both signs, which was excluded above.
Assign each ambiguous point any remaining input.

Finally each point y of profile Cᵢ receives a colour (i,e) avoiding
the colours of its adjacent sinks of assigned input i. Indeed, after
enlarging the test if necessary, no y can be adjacent to forced
sinks of that input of both signs, by the same simultaneous sampling
argument. All ambiguous points assigned i have the same sign eᵢ,
and the path rule prevents a conflict between that sign and the
opposite forced sign. Two points of profile Cᵢ are independent on a
sufficiently high region, by the hypothesis for Gⱼ. All the required
enlargements can be made before applying the colouring rule, as the
excluded finite patterns remain absent under further enlargement.

This gives a proper four-colouring on a high region, the final
contradiction.

[Two blocks or two independent sides](cuts.md) refines the
four-colour alternative when each high support is independent
on a sufficiently high region.
