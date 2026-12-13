# Opposite ordered signs are unavoidable

**In every representation there are a high probe H and a low
probe L with [H,L] = + and [L,H] = −, up to reversal of red.**
In particular, on a countable base there are a high blue chain
and a low blue chain with all red arrows across them pointing the
same way. Each chain meets every finite test at its end.

[ConstantChains.lean](../../ConstantChains.lean) proves the chain
assertion from the two signs. In either sampling order the red
arrow goes from the high point to the low point. On any base
one can prescribe countably many finite tests and eventually
pass each one. For this conclusion we need no condition on
the two marks at a return middle. Separation would yield
additional common middles.

## Reduction to a single extra class

Assume toward a contradiction that every reciprocal crossing has
equal signs in its two sampling orders. The [reciprocal
theorem](../reciprocal.md) supplies at least one such crossing.
By [the component theorem](README.md) the paired probes lie in
complete bipartite components with independent sides. Each side
is detected at its end by one mark on a fixed return middle.
The number n of components is [at most six](six.md).

There must be an unpaired probe by the [target calculations](large.md).
Every probe sends an ordered crossing by the [hit theorem](../rectangle/hit.md).
Hence the [two-end exclusion](halves.md) lets us take all unpaired
probes to be high. Call this extra class U. The [common component
theorem](same.md) lets us number the components starting at zero
and orient red so that every crossing from U has sign + and ends
in component zero. Every high probe of component zero hits every
member of U with sign +. In particular U has no joint red pair,
by sampling one such high probe before the pair.

Write Hᵢ,Lᵢ for the high and low sides and Wᵢ for a return middle
of component i. Use 1,2 for +,− and 3,4 for <,> as in the
[large calculation](large.md). For S in U fix L in L₀ with
[S,L] = +. The following restrictions hold.

* S has no mark 3. At zero its mark is 2. Indeed S misses every
  P in H₀ by [claim 1](README.md) applied to P,L. This precludes
  mark 4 there. Mark 1 would force L to have mark 3 by the
  return-sign rule, whereas its mark is 4.
* All ordered crossings into S have sign + by the
  [two-step argument](same.md). None comes from L₀, since a
  reciprocal pair cannot have a common ordered target.
* Choose any negative conditional low companion N at S.
  By [the one-way neighbour theorem](neighbours.md), reversing
  the sign convention there, [N,L] = −. Hence N is in Lⱼ with
  j different from zero. The mark of S at j is 1. Indeed mark 4
  would force S to hit Hⱼ, excluded by claim 1 since S is jointly
  red to N. Mark 2 would force N to have mark 3 at j by the
  conditional return-sign rule. This proves n ≥ 2.

## Assigning targets at ordinary points

Use all probes as potential targets. For each point, end and red
sign choose a target as in [the previous assignment](large.md).
Give priority to compulsory classes, then use the other classes,
breaking ties by increasing index. U is last at the high end and
is never compulsory. The compulsory high classes have mark 4 at
their index and the compulsory low classes have mark 3. Each
chosen target is an actual probe of the prescribed sign at that
ordinary point. Existence follows from [signed
thresholds](../../TailIteration.lean).

At any paired probe the chosen opposite-end indices are generically
both its own index. This uses the [partner calculation](partners.md),
which allows U as a possible high target. At S in U the chosen
low indices for + and − are generically zero and some j with
mark 1, respectively. Indeed the fixed L is generically available
for + and no low class is compulsory. For − take the conditional
marginal of the actual chosen targets. Their generic index passes
to that marginal because the class is detected by one fixed mark.
The preceding restriction on N applies. Finally both chosen high
targets at S are generically paired. Otherwise a conditional choice
from U would give a joint red pair within U. Membership in U passes
to the marginal since it is the simultaneous absence of the n
marks 3.

## Exhaustion

[extra.cpp](extra.cpp) repeats the [profile elimination](large.md)
with the following changes.

* Generate middle matrices up to the same permutations and
  reversals. Before specifying the distinguished component, end
  and sign, apply only the compulsory part of the mark row test
  to paired classes. This applies also when saving five-element
  restrictions for n = 6. For each surviving full matrix move
  **each** possible distinguished index to zero and try both red
  and both blue orientations independently. Remaining indices may
  have any fixed order since target selection takes place afterwards.
* Use local index n for U, global key 2n. Its mark rows have no
  3, start with 2 and include 1. In the full test, same-end
  targets of paired high probes may belong to U. The test
  `target` at U omits restrictions attached to a particular
  component coordinate. The return-sign and ordinary triangle
  tests still apply at every coordinate.
* Use the four chosen indices just proved for generic samples,
  with the same rule as before for recording additional hits in
  earlier compulsory classes. A chosen high index n has no low
  counterpart for the disjointness test. The generic copy of a
  profile at the high end is identified by the unique mark 3
  for a paired class or by its absence for U. As before this
  tagging only needs disjoint high and low regions.
* In `flag` enforce the ordered directions just proved between
  U and component zero, the restrictions on mixed hits involving
  U, and blue within U. The comparisons of ordinary samples,
  middle profiles, paired classes, chosen targets and witnesses
  are tested as in the previous calculation. In particular the
  two orders of comparison between a pair of chosen targets are
  tested at a single ordinary point.

Compile separately at each size with GNU C++17 and libstdc++.

    for size in 2 3 4 5 6
    do
        g++ -O3 -march=native -std=c++17 -DSIZE="$size" extra.cpp -o /tmp/ra79-extra
        /tmp/ra79-extra
    done

The prefix counts are as in [large.md](large.md), stopping at
the requested size. Here are the eight final counters in the
same order, with one line for each size from two to six.

    32 4 0 0 0 0 0 0
    684 270 44 24 2935 162 24 0
    25808 18407 2484 2061 507512 772 1328 0
    552040 28040 4731 3277 1964419 2493 1158 0
    36600 11358 2914 498 656661 5702 111 0

The first counter includes the choices of distinguished index and
orientations after the preliminary elimination. The last counts
unresolved cases. It is zero at every size. This finishes the
contradiction subject to the external computations cited here.
