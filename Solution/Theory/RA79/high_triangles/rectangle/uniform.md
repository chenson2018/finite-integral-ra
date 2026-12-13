# A red rectangle of constant sign on any base

**In every representation there is a high blue chain A and a low
blue chain B such that each meets every finite test at its end and
every pair across A,B has the same red sign.** There is no restriction
on the cardinality of the base.

Equivalently, there are a high and a low probe carrying sets with
this constant sign. Such sets are automatically blue chains. Any
two points on one side send the same red sign to any point on the
other side. They cannot form a red triangle, so they are blue, and
blue has no directed triangle. The formulation in terms of probes
follows by extending the end tests together with each set to an
ultrafilter.

One can additionally require [common middles](#common-middles-on-any-base).
The proof first establishes the rectangle alone.

## Reduction

Suppose there is no such constant rectangle. Write [P,Q] for the
comparison sampling P first and Q second. A hit means this entry
is red. A crossing is a hit between opposite ends. A reciprocal
pair consists of a high and a low probe hitting each other.
Probes occurring in such pairs are called paired.

By [separation](ambiguous.md) every reciprocal pair is separated
by every return middle for that pair. It has a red rectangle and
both signs are possible on joint red comparisons. Thus there is
no common ordered hitter or common ordered target, since that
would force a single sign by sampling before or after the joint
pair. This also excludes a common ordinary hitter.

The [density argument](density.md) now gives exactly the following
properties used in the [component calculations](../parallel/large.md).

* There are at most six nontrivial components. There is at least
  one by [reciprocity](../reciprocal.md).
* Each component is complete bipartite, and each side has no
  internal joint red comparison. Each component has a fixed
  middle Wᵢ. Its high side Hᵢ and low side Lᵢ are detected at
  the respective ends by marks < and > at Wᵢ.
* Between distinct components, opposite ends have only blue
  ordered comparisons.
* Inside any red rectangle whose sides meet every finite test at
  their ends we can find a **parallel** pair, meaning a reciprocal
  pair with equal ordered signs. In particular, both sides may
  first be restricted by any conditions belonging to the original
  probes.

We will reuse the finite profile calculations. The point of the
last property is to restore an equal-sign pair *where a generic
target is missing*, even though some other pairs have opposite
ordered signs.

## Unpaired probes

By the [source and partner theorem](source_partner.md), all
crossings from unpaired probes end at paired probes. If H is
unpaired high, [H,L] = d is red and P is a high partner of L, then

    [P,H] = d,    [P,L] = −d,    [H,P] = <,    [L,H] = <.

Here −d denotes reversal of sign. Joint red comparisons between H
and each opposite-end probe have a unique sign. This applies with
the ends exchanged as well. Every probe sends a crossing by the
[hit theorem](hit.md).

The test `signs` below excludes two different outgoing signs at H.
Every incoming crossing then has the same sign as the outgoing
ones by the [two-step theorem](../parallel/turns.md), since two
successive one-way crossings with different signs would pair H.

The tests `ends` exclude unpaired probes on both ends at once.
If there are unpaired probes, call their end high. The
`component` tests force all their outgoing crossings to have
the same sign and end in one component. Indeed the positive test
for two sources H,K hitting L,M respectively, with partners P,Q
of L,M, excludes hits from P to Q or L to M. For distinct components
these two misses are impossible. At the middle separating Q,M,
P cannot be marked > and L cannot be marked < by the two misses.
The other blue marks would put them in the component of Q,M.
Thus both have red marks, a common target.

Name the common sign + and the receiving component zero. Every
member of H₀ hits each unpaired high probe in sign +, so the
unpaired class has no joint red edge. In reverse order each
unpaired probe misses every member of H₀, since it hits a member
of L₀ and no reciprocal pair has a common hitter.
No incoming crossing can
come from L₀ by the common target exclusion.

## Both signs in the paired component

At every paired probe a generic ordinary sample has targets of
both signs on the other side of its own component. To prove this,
suppose sign d is absent on a set in such a probe. Take a red
rectangle with a partner, and restrict it to that set and the two
component marks. Find a parallel pair inside it by density. Call
the endpoint with the missing sign N and its partner Q. Thus
[N,Q] = [Q,N] = −d.

Choose opposite-end targets in sign d at generic samples of N.
Their conditional marginal S is outside the indicated side since
the mark test for that side passes to the marginal. If N misses S,
[claim 2 for parallel pairs](../parallel/README.md) forces Q to
hit S. Sampling Q before the joint comparison from N to S would
give [Q,N] = d, impossible.

Thus N hits S, so S is unpaired by the exclusion of intercomponent
crossings. This already finishes the argument if all probes are
paired. Otherwise S is high and N low. By the unpaired sign result
[N,S] = +. By uniqueness of the joint sign at S this gives d = +.
Choose L hit by S, and any partner P of L. The test `incoming`
excludes this configuration with [Q,N] = [N,Q] = −. This proves
the assertion.

## Applying the profile checks

If there are no unpaired probes use the calculations for
[up to three](../parallel/three.md), [four](../parallel/four.md)
and [five or six](../parallel/large.md) components. For clarity,
at each component one may choose the actual probes representing
it in the middle matrix to be parallel. Generic probes on its
two sides can have either ordered sign pattern. The profile checks
require *both directions of ordinary red comparisons* across those
sides. This holds since both signs occur jointly for every such pair.
All disjointness tests on targets use the absence of a common hitter.
The assignment of the two opposite-end indices at a generic sample
was just proved. The other tests concern marks, blue comparisons,
ordered triangles and ordinary witnesses and are unchanged.

If there are unpaired probes, apply the [extra class
calculation](../parallel/extra.md). To check its mark restrictions
let S be unpaired high and [S,L] = + with L in L₀. We have
[S,W₀] = − by the source and partner argument. For any negative
conditional low companion N of S that argument gives [N,W₀] = <,
so N belongs to Lⱼ with j different from zero. We claim

    [S,Wⱼ] = +.

Mark < would pair S. Mark − would force [N,Wⱼ] = < by the
conditional return rule. If the mark were >, sample ordinary x,y
from the joint comparison S to N in sign −. We can require that
x has mark > at j and y has a positive target Q in Hⱼ by the
preceding section. Then x hits Q by its mark. Sampling Q after
x,y is impossible since x to y is negative and y to Q positive.
This proves the claim without assuming equal ordered signs at N.

Consequently the two low target indices at a generic sample of S
can be chosen exactly as in the extra class calculation. All its
remaining restrictions on the extra class were established above.
The calculation excludes every size from two to six, and j different
from zero already excludes size one. This finishes the contradiction.

## The six additional calculations

Run `python3 -B uniform.py` here with standard Python. The
[checker](uniform.py) regenerates the clauses and verifies the
[certificate](uniform.json) by [unit propagation](../matching/octahedron.py).
The counts are generated clauses, retained clauses and extra deductions.

    signs 13005 333 170
    component1 247817 971 688
    component-1 247816 1309 569
    ends1 247822 1195 589
    ends-1 247822 1025 516
    incoming 82711 485 338

Use [the sampling rules](../parallel/turns.md). A witness tuple
(i,j,a,b) uses a coupled blue side i,j and an ordinary witness
receiving signs a,b from those samples. Test witnesses separately.

* In `signs` take H,L,W,N,V,P,T,Q,U in that order. H hits L,N
  in signs +,− respectively. Take L,N themselves as conditional
  companions. W,V are the return middles. P,Q are partners of L,N
  with return middles T,U. Use the source and partner comparisons
  and separation of the paired contacts. The witnesses use V,N
  with −,+, U,N with the two equal sign choices and T,L with all
  four sign choices.
* In `component` and `ends` use H,L,P,K,M,Q at indices zero to
  five. H,K are unpaired sources, L,M their targets, P,Q the
  respective partners of those targets. H is high. K is high for
  the component tests and low for the end tests. H hits L in +,
  K hits M in the displayed sign. Use the forced comparisons from
  the source and partner theorem and the sign restrictions at each
  source. Take return middles for H,L and P,L and K,M and Q,M
  in order. Adjoin opposite-end companions to H,L,K,M in the
  signs opposite to the outgoing hit at each source and matching
  it at its target. Each companion is followed by a return middle.
  Use every sign choice on each blue side of the eight returns.
  In the positive component test require at least one of the two
  same-end hits discussed above.
* The test `incoming` is [the partner test](../parallel/partners.md)
  case zero with S,L,P,N,Q as roots. Replace the requirement
  [L,P] = − by separation on the P,L return. All companions, the
  late negative target, its middle and the ordinary witnesses are
  as in that test. Only this calculation uses overlap on probe rows.

## Common middles on any base

**The two outer chains can be chosen with a third, disjoint blue
chain between two fixed ordinary bounds. For every two finite
subsets of the outer chains, infinitely many members of the third
lie above the selected high points and below the selected low
points in blue.**

Take a high and a low probe carrying the constant rectangle just
proved. They are reciprocal. If they have a separator, keep them.
If they have none, name the ends and signs as in the
[companion theorem](../parallel/next.md). That result supplies a
new pair H,N with a separator and a constant rectangle, using any
negative conditional low companion N at H. Reverse the normalization
if needed. Thus both requirements hold on the same pair.

Apply the [three-chain argument](bridge.md) to this separated pair,
intersecting the two outer sets with their constant rectangle.
The common middle requirement passes to subsets. The Lean theorem
[constantMiddlesOfRectangle](../../ConstantMiddles.lean) proves
this step. The finite checks giving the initial pair are external.
The [countable proof](refinement.md) reaches the same conclusion
from opposite ordered signs without the matrix argument on cardinals.
