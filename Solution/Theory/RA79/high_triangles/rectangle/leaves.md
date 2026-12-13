# Signs at neighbours of a leaf

Use the [finite table](reciprocity.md) with equal neighbourhoods
merged, as in the [rectangle decomposition](blocks.md). Two probes
at the same end have the same class precisely when they have the
same set of opposite-end partners. We call a class of degree one
a leaf.

Suppose H is in a high leaf with unique low neighbour class B.
Let K be a high probe partnering B outside the class of H.
Then K has a partner M outside B. In this situation **all
contacts of the class of K have constant signs**. There is a
single sign d with

* every joint comparison from this class to B having sign d,
* every joint comparison from this class to any of its other
  neighbour classes having sign −d.

Here all the joint comparisons across an edge are red by
[reciprocity](reciprocity.md). The statement also holds on
interchanging the ends. No acyclicity assumption is needed.

Under the joint separation hypothesis, Lean proves the sign
statement in [`leaf_class_signs`](../../CrossLeaf.lean). See
[`leaf_separator` and `leaf_no_hits`](../../LeafMarks.lean) for
the blue marks and the prohibition of simultaneous hits below.

## Proof

Choose a separator S of K,M. Thus [K,S] = < and [M,S] = >,
where brackets denote ordered sampling with the left probe
first. Since the partner sets of H,K are comparable,
[they have no joint red comparison](blocks.md). Consequently
[H,S] cannot be > by sampling H,K,S. It cannot be < either by
sampling H,M,S, as H misses M. Write r for its red sign.

Take a conditional low companion D of H in sign r. Then D belongs
to B by reciprocity, and [D,S] = < by the
[sign rule](repeated.md#signs-at-a-middle). Here S is a mixed
middle by sampling it after K,M. The comparison [D,M] must be
red, since D > M > S would contradict D < S. Sampling K,D,M
gives

    [K,D] = [D,M] = −[K,M] = d.

Moreover every joint comparison from K to D has sign d, by
sampling M last. Thus [D,K] = −d. Sampling D before any joint
comparison from K to M shows that this comparison has sign −d.

Now let L be any probe in B. The mark [L,S] cannot be > since
[D,L] = > by independence within B and [D,S] = <. If [L,S] = <
then L hits M, and the argument with L in place of D gives
the prescribed sign d from K to L.

If [L,S] is red, take a conditional high companion X of L in
that sign. Then [X,S] = >, so [X,K] is red. Since X partners
L it also partners D. The triangle X,K,D forces [X,K] = d.
Sampling X before a joint comparison from K to L now forces
that comparison to have sign d.

Thus the sign on B is fixed. Varying M gives the opposite sign
on every other partner. Replacing K by a probe of the same class
does not change d because the original D,M remain partners
of this probe and [D,M] = d. This proves the result.

## Consequences

Each such class of K is unmarked in the
[rectangle decomposition](blocks.md). Its labels to classes at
the opposite end are constant on the corresponding ordinary regions after
enlarging the finite extreme tests. Otherwise a limit of exceptional
ordinary pairs would contradict the probe conclusion.

If a class has two distinct neighbours each adjacent to a leaf
other than that class, then it has degree two and the signs on
the two edges are opposite. Indeed each of the two neighbours
requires its own sign to oppose all the remaining signs.

Every separator of H and a probe in B separates the entire pair
of classes. To see this, let T be such a separator and L the
given probe in B. For any probe P of the class of H, the mark
[P,T] cannot be > by independence from H. A red mark would
give a conditional companion in B with mark <, forcing it to
hit L, also impossible. Thus [P,T] = <. For Q in B the mark
[Q,T] cannot be < by independence from L. A red mark would
give a conditional high companion with mark >, forcing it to
hit H despite its partner set containing all partners of H.
Hence [Q,T] = > as claimed.

## A leaf attached to a vertex of degree two

Suppose B has exactly two neighbouring classes, the class of H and
that of K. Fix a separator T of K with one low probe of B.
Then **every probe of B sees T by > and every probe in the class
of H sees T by <**.

In fact no member of B can have mark < since it misses the low
endpoint. A red mark forces a high companion with mark >, hence
hitting K. But this companion would have to be in the class of
K or in the class of H, and neither class can hit K. A probe of
the class of H cannot have mark > since it misses K. A red mark
would force a low companion of mark < in B, again impossible.

**No ordinary point can hit both a probe of the class of H and
one of B.** Suppose x has such hits to P and L respectively.
The hits have opposite signs by the red triangle law. Thus x
cannot have a red mark at T. The target of that sign would need
the blue mark opposite to its own end, contrary to the previous
paragraph.

* If [x,T] = <, then x hits every member of B by the blue
  triangle rule. At a generic sample p of P the comparison from
  x to p is the prescribed red hit. A low target of p in the
  sign from p to x belongs to B, giving a forbidden triangle
  with p and x.
* If [x,T] = >, then x hits every probe in the class of H and
  also K itself. Fix the original L and write d
  for the constant sign from the class of K to B. The triangle
  x,K,L forces the sign from x to L to be −d. A generic sample
  l of L therefore sees x by d, and has a high target in sign d.
  We can require this target to be in the class of H by
  conditional sampling as below. This already gives
  a forbidden triangle with l and x.

The generic target statements follow directly by conditional
sampling. At P choose low targets of the two signs. Each marginal
is a partner of P, hence lies in B. At L the high target in
sign d has a marginal partnering L outside the class of K by
the constant joint sign on K,B. Membership in any given class
can be tested on a single set by the [finite table](reciprocity.md).
Thus the actual targets are in the prescribed classes at generic
samples. This argument needs a hit from x to the chosen K only.

Finally, for **every** L in B and M partnering K outside B one
has [L,M] = d. Indeed in the proof with the separator S above,
the possibility of a red mark at L required a high partner of
L hitting K, just excluded. The theorem
[`leaf_next`](../../LeafMarks.lean) gives the mark and ordered sign.

In particular consider a five-vertex path with both leaves high
and centre K, with the two low classes B and D. Then every joint
comparison from B to D has the sign from K to B. For L in B
and M in D choose separators at K,L and K,M. By the preceding
proof L has mark > at the first and < at the second. M has
the opposite marks. Sampling these separators after a joint
comparison excludes both blue directions. Taking K first fixes
the red sign.
