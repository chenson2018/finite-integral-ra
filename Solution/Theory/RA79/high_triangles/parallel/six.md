# At most six components with equal signs

A *parallel pair* consists of high H and low L with [H,L] and [L,H]
red of the same sign. A reciprocal pair only requires these entries
to be red. Form the bipartite graph on high and low probes whose
edges are reciprocal pairs.

**Theorem.** At most six components contain a parallel pair. In fact
at most six parallel pairs can be chosen such that for distinct
indices i,j the pair Hᵢ,Lⱼ is never reciprocal. Other reciprocal
pairs, including those with opposite signs, are unrestricted.

In particular, when all reciprocal pairs are parallel, there are
at most six nontrivial components. As in the
[component argument](README.md), for any such component take a
mixed return H,W,L at one of its edges. The high side of this
component is exactly the set of high probes with mark < at W,
and dually the low side is exactly the set of low probes with
mark >. The forward inclusions hold by the argument for complete
bipartiteness. The reverse inclusions follow because W separates
any such high and low probes, forcing a reciprocal pair. Each of
these sides is clopen since a mark is determined by membership
of a fixed ordinary set in the ultrafilter.

## Marks and signs

Take one mixed return Hᵢ,Wᵢ,Lᵢ at each of the selected pairs. The
only facts needed about these returns are that the Wᵢ are
nonprincipal and the marks of Hᵢ,Lᵢ at Wᵢ are <, > respectively,
by [claim 3](README.md). In particular for any i the ordered entries
with Wᵢ as a column are diversity labels. Consider index j distinct
from i.

* Hⱼ cannot have mark < at Wᵢ, since otherwise Hⱼ,Lᵢ are
  reciprocal. Indeed in either sampling order the only possible blue
  comparison would put Lᵢ below Hⱼ. Taking Wᵢ last rules this out.
  Dually Lⱼ cannot have mark >.
* The two marks of Hⱼ,Lⱼ at Wᵢ cannot both be red. Taking Wᵢ last
  with the two different orders on Hⱼ,Lⱼ would require opposite
  red signs at a fixed entry.
* If Hⱼ has mark > at Wᵢ then Hⱼ hits Hᵢ by sampling Hⱼ,Hᵢ,Wᵢ
  in that order. Dually mark < at Lⱼ forces a hit on Lᵢ.

It follows that at least one of Hⱼ hitting Hᵢ and Lⱼ hitting Lᵢ
holds for every ordered pair j,i.

Choose one pair as index 0. Record for each remaining pair the
triple (u,x,y) given by these rules.

* The first bit of u is set for mark > at Hⱼ on W₀. The second
  bit is set for mark < at Lⱼ on W₀. Thus u is 1, 2 or 3.
* The red sign x is [Hⱼ,H₀] when the first bit is set and [Hⱼ,W₀]
  otherwise.
* The red sign y is [Lⱼ,L₀] when the second bit is set and [Lⱼ,W₀]
  otherwise.

All these records are distinct. Two pairs with the same record
have their high probes hitting a common column with the same sign,
so neither high probe hits the other. The same holds on the low
side. This contradicts the preceding conclusion. Hence we may
index the remaining pairs in strictly increasing lexicographic
order of their records.

## Exclusion of seven pairs

Run `python3 -B six.py` here using the Python standard library.
The output `17494 9659` gives the number of original clauses and
the number of additional clauses checked by
[reverse unit propagation](../matching/octahedron.py). The
[certificate](six.json.gz) is untrusted.

Number Hᵢ,Lᵢ,Wᵢ as 2i, 2i+1, 14+i for 0 ≤ i < 7. Each comparison
selected by `active` gets one of the four labels +1,−1,+2,−2 for
+,−,<,>. These comparisons consist of ordered pairs of distinct
indices within each of the three lists H,L,W, and all comparisons
from H or L to W. Enforce the end restriction on blue labels and
all ordered triangle rules with three active comparisons. Impose
the marks and implications above for every i and j. Finally forbid
a pair of records out of strictly increasing order. The verified
conflict excludes seven pairs, proving the theorem.
