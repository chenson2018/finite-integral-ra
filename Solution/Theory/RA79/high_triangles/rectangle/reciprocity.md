# A finite table for all red edges across the ends

In any nonempty representation of 79₈₃, take a high probe H and
a low probe L. Write [H,L] for the comparison when H is sampled
first, then L. The following are equivalent.

1. Some joint sampling with marginals H,L has red edges.
2. At least one of [H,L] and [L,H] is red.
3. Both are red.
4. A free probe W has [H,W] = < and [L,W] = >.
5. Some sets in H and L have every pair across them red.

Here red allows either sign. A joint sampling can be any
ultrafilter on ordered pairs with those marginals.

## Proof

The [two-miss exclusion](hidden/exclude.md) proves 1 implies 2.
It uses the [partner restrictions](hidden/partners.md).

For 2 implies 3 exchange ends and signs as necessary to assume
[H,L] = + and [L,H] blue. Take any negative conditional low
companion N of H. This means choosing a low probe on the negative
neighbours of each high sample, sampling from that probe and
taking the second marginal. Such choices exist by the
[extreme point lemma](../../Returns.lean).

* H hits N by the [forced reverse hit theorem](forced.md).
* If [H,N] = − then N hits H since
  [one-way hits have one sign](../parallel/unilateral.md).
  If [H,N] = + use the [mismatch theorem](mismatch.md) instead.
* The [first path test](hidden/negative.md) now forces
  [H,N] = − and [N,H] = +. It uses the already established
  implication 1 to 2. The [second path test](hidden/positive.md)
  excludes these remaining signs.

The key to the path tests is to sample L before H, obtaining
ordinary y < x. On that edge take a red path x → z → y.
The third point has a free marginal because a fixed point on
such a path would contradict [H,L] = + in the other order.
The tests keep several actual choices of target probes at these
same three ordinary points.

Now 3 implies 4 by [separation](../parallel/separated.md).
The [red rectangle lemma](../../UniformRed.lean) proves 4 implies 5.
For 5 implies 1 simply sample one endpoint after the other.

## Ordinary consequence

There are a finite test F and a finite family of triples of
blue chains Aᵢ,Bᵢ,Cᵢ with the following property. For **every**
x high over F and y low over F,

    x and y are red  iff  some i has x in Aᵢ and y in Bᵢ.

Each Aᵢ meets every high test and each Bᵢ every low test. All
of Aᵢ × Bᵢ is red. The bounded chain Cᵢ supplies infinitely many
common blue middles above any finite selection in Aᵢ and below
any finite selection in Bᵢ. This is stronger than covering
[the sets of endpoints](active_cover.md).

Indeed for each separated pair and each separator use
[commonMiddles](../../CommonMiddles.lean) to choose one such triple
whose sets belong to the three probes. If no finite family works,
choose a red edge missed by each proposed finite family at each
finite test. Extend the tails under simultaneous inclusion to an
ultrafilter. The endpoint marginals are high and low and jointly
red. By 1 implies 4, they have a separator. The selected rectangle
for these marginals must then contain the chosen edge generically,
contradicting the tail on which it is missed.

[CrossTable.lean](../../CrossTable.lean) formalizes this deduction
in `crossTable`. [CheckedReciprocity.lean](../../CheckedReciprocity.lean)
supplies its `JointSeparation` hypothesis in `jointSeparation` and
proves all five equivalences in `reciprocity`. The [finite checks
in Lean](../lean/README.md) include a shorter derivation of the
one-sign rule. No countability hypothesis is needed.

Partition each region by the vector of membership in its outer
sets. A high class and low class are red across exactly when the
two vectors have a common index. Otherwise they are entirely
blue, low below high, after enlarging F by the test of
[extreme order](../../Extremes.lean). This finite table does
not yet specify the directions of the red edges.

[CrossGraph.lean](../../CrossGraph.lean) constructs the reduced
graph by equality of neighbourhoods. [CrossRegions.lean](../../CrossRegions.lean)
proves the passage to ordinary points in `region_cover`,
`region_pairs` and `region_edges` under the same hypothesis.
