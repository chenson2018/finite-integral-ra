# Three components cannot supply both signs at both ends

Assume that every reciprocal crossing has equal red signs in the
two orders. A high or low probe P is a *target* of an ordinary point
x in sign d if [x,P] = d.

**Theorem.** No list of at most three nontrivial reciprocal components
supplies every ordinary point with high and low targets of both signs.
In particular, if every end probe has a reciprocal partner, there
are four to six components.

For the last assertion, each sign occurs on probes at each end by
the [signed threshold lemma](../../TailIteration.lean). The upper
bound is the [six-component theorem](six.md).

## Mixed signs on a single side

Suppose such a list exists. Use the
[structure of components](README.md), writing Hᵢ and Lᵢ for the
high and low sides of component i. Take one return middle Wᵢ for
each component. Throughout, the end probes considered as targets
are restricted to the listed components. Use +1 and −1 for red
and +2 and −2 for < and >. The end b = +2 means high, b = −2 low.
The mark of a point or probe at i is its ordered label to Wᵢ.

Recall these properties.

* Hᵢ and Lᵢ are detected on their respective ends by mark +2
  and −2 at i. Every high probe in Hᵢ and every low probe in Lᵢ
  hit each other, with the same sign in both orders. Hence no
  ordinary point can hit both a member of Hᵢ and a member of Lᵢ.
  Within a side of a component there are no joint red contacts.
* At different indices, all ordered comparisons between opposite
  ends are blue. Here we use [components.py](components.py) and
  the associated proof.
* If an ordinary point has mark −b at i, it hits every probe on
  end b of component i by the ordered blue triangle rule.
  If it has red mark d, every target on end b of sign d has mark
  −b at i by the [return-sign rule](../alignment/README.md).

Call x *mixed at i* when x has targets of both signs on the same
side of component i. If the targets are on end b, the mark of x
at i must be −b. Mark b would make x hit the opposite side, and
a red mark d would require its target in sign d to have mark −b
instead of b. Furthermore,

> A point mixed at i is blue to every other point with the same
> mark there.

Indeed both points hit all the probes on the indicated side. Choose
a target of the mixed point in the sign of a putative red edge from
it to the second point. Sampling that target last is impossible by
cyclicity.

Every ordinary point is mixed at some i. Its high target indices
and low target indices are disjoint, and both signs are required
at each end. With one component even the disjointness is impossible.
With two, every point is mixed on the high side of one component.
Colouring by this index gives a proper two-colouring, impossible
by [the chromatic lower bound](../../Chromatic.lean). Henceforth
use three components, numbered 0 through 2.

## Assigning an index at the ends

At each probe P in Hᵢ, a generic ordinary sample is mixed on Lᵢ.
To see this, suppose sign d on Lᵢ is missing on a set belonging
to P. On that set choose a low target of sign d in a different
listed component. The conditional marginal Q is low and belongs
to some Lⱼ with j distinct from i. Indeed choose the generic index
among the finitely many options. Membership in Lⱼ is a test of a
single mark, so passes to the marginal by taking Wⱼ last.

There is a joint contact from P to Q of sign d. For any R in Lᵢ,
the dual of [claim 2](README.md) on P,R forces R to hit Q since
P misses Q. Sampling R before that joint contact gives [R,P] = d.
Thus [P,R] = d too, contrary to the generic lack of sign d on Lᵢ.
The low case follows by interchanging ends.

Choose for each ordinary point one index where it is mixed. We
require that at each listed end probe the chosen index is generically
its own component index. This can be done simultaneously. First
restrict the two ends to disjoint ordinary regions given by a common
finite test as in [uncovered](../../Extremes.lean). On the high region
give priority to the unique i with mark +2 at a point mixed at i,
when the mark +2 occurs exactly once. Use the dual rule on the low
region. Each listed probe meets these requirements generically by
the preceding argument and the mark tests.

## Finite profiles

Run `python3 -B three.py` in this directory with the Python standard
library. The output is

    806 2 0

The checker uses the four labels and the forbidden ordered triangles
from [aligned.py](../alignment/aligned.py). It enumerates the matrix
w of ordered comparisons of the Wᵢ, with blue diagonal since each
probe is nonprincipal. Impose the ordered triangle rules on triples
of distinct indices. Relabelling the components and reversing red
or blue independently leave 806 matrices.

An ordinary profile X = (x,i) records the three marks x and the
chosen mixed index i. Write `cls` for the pair (xᵢ,i). At an end
probe, the generic profile has class (b,i) for its end and component,
and the mark b occurs only at i. The checker tracks sets of possible
ordinary profiles S, possible generic profiles E for each of the six
classes, and possible ordinary comparisons D between profiles. For
each i the generic profile at Wᵢ must be an ordinary profile with
marks equal to row i of w. Several ordinary points or probes can have
the same profile.

* Impose all ordered triangles from an ordinary point to two
  W columns. For a possible ordinary label d from X to Y = (y,j),
  `permit` checks the triangles with each W column sampled last.
  For a red edge also exclude equality of marks at i or at j by
  the mixed property.
* When Y is the generic profile of a probe on end b in component j,
  `target` imposes further necessary conditions on an ordered label
  from X to that probe. A blue label must be b and requires xⱼ
  different from −b. A red label d requires xⱼ different from b
  since X cannot hit both sides, and every coordinate where x has
  mark d must have mark −b in y. In particular xⱼ differs from d.
* Require a target of each sign d at each end b. When b = −xᵢ
  we can require this target in component i by the choice of mixed
  index. The preliminary filter in `profiles` just requires some
  eligible target index j, using xⱼ different from b and d.
* Between end profiles, `incompatible` checks prescribed comparisons
  using actual edges between generic samples. At least one red
  direction must occur between opposite ends in one component. This
  weaker requirement also applies to [arbitrary signs](../rectangle/isolated.md). Opposite ends in
  distinct components have the prescribed blue order. On the same
  end within a component require its blue order. No comparison is
  prescribed here between different components on the same end.

## Elimination

For each ordinary profile require a possible comparison to each
middle with its prescribed mark, an ordered comparison to some
possible generic profile in every end class, and the four signed
targets described above. For each possible generic profile require
an ordinary profile and compatible comparisons to some possible
profile in every end class. Delete failures repeatedly. Every middle
and each end class must retain at least one possible profile.

There is also a three-colour exclusion. Suppose for a fixed blue sign
a and offset u equal to 1 or 2 that every remaining (x,i) with xᵢ = a
satisfies xᵢ₊ᵤ = −a, indexing modulo three. Colour these profiles by
i+u and the others by i. Points of the same colour coming from the
same case have the same chosen index and mark there. Across the
cases the point from the second case is mixed at the common colour
and the other point has the same mark there. Thus this is a proper
three-colouring, impossible by the chromatic lower bound.

Two matrices survive this first pass. On each of these, also delete
a comparison whenever some required ordinary triangle witness
is missing. Specifically for each positive numerical label d and
each legal triple (d,b,a), a d-edge from X to Y requires an ordinary
profile Z with edges of labels a and b from X and Y respectively.
The two bit sets must intersect. Delete a failing edge and its
converse. This tests all directions.

Finally branch on whether a possible generic profile actually
occurs on its specified end in that component. If it does, every
remaining ordinary profile needs an ordered comparison to it, and
all remaining end profiles must be compatible with it in both
orders. Otherwise delete it from the possible generic set. Each
recursive step either forces or removes a previously undecided
profile. The score only selects the next one to test. A branch
with no scored conflict would conservatively be retained. No
branch survives, completing the exclusion.
