# Two blocks or two independent sides

Keep the [notation for ordinary returns](README.md). Suppose that
for every high probe H its support is independent on some high region.
The region may depend on H. We do not assume a chromatic lower bound.

Then at least one of the following holds.

1. Some high region is three-colourable.
2. Some high region can be covered by two blocks. A block is a set
   with no directed red path of length two.
3. There is an ordinary return h < w < p with middle marginal W such
   that A = {x : W < x} and B = {x : x < W} are both independent
   on some high region. On that region these two sets and the two
   red signs to W form a four-colouring. If the first alternative
   fails, each of its four classes contains an arbitrarily high centre
   of a red star with a neighbour in each other class, all four points
   high simultaneously.

There is an additional ordered comparison rule in the third case.
Write I(H) for the set of high probes hitting H. For the source H
of the return, **every high Q with [Q,W] = 3 satisfies I(Q) = I(H)**.
In fact the family of all sets I(H) is an antichain under inclusion.

## Return rules without a chromatic hypothesis

For each H choose p in H inside a high region on which H is independent,
and take the return from H to p. All high probes K of either red sign
at a fixed q in this independent part of H concentrate outside H.
Thus q cannot see W by a red sign, by the aboveMiddle argument of the
[main proof](README.md). This suffices for that proof of A = H on a
sufficiently high region. Rules 1 and 3 for marks still hold, as does
the assertion in rule 2 that every high probe in A hits every high
probe in B, sampling the former first.

Suppose I(H) ⊆ I(K) and X belongs to I(K) outside I(H). The mark
[X,W] cannot be 4. If it is 3 then every P in I(H) hits X. Such P
exists, and P,X are jointly red. For a red mark rule 3 also gives a
joint red pair X,P with P in I(H). In both cases P,X hit K, contrary
to independence in a high region. This proves the antichain assertion.
For Q in B the inclusion I(H) ⊆ I(Q) follows from rule 2, hence equality.

If one of these returns has B independent on a high region, we have
the third alternative. Its star assertion follows by restricting to any
smaller high region. If every vertex of one class lacks neighbours in
at least one other class, recolour each of these vertices by a missing
neighbour colour. They are independent, so this would give three colours.

Otherwise every chosen return has simultaneous high red pairs in B.
This is all that is needed from the chromatic assumption for the
ordered calculations and subsequent arguments of the main proof.
The three-input case gives the first alternative. We strengthen the
two-input argument as follows.

## Two inputs give a cover by two blocks

For distinct indices i,j in {0,1}, recall that a sink X in Sᵢ has
red mark e at Wⱼ, and [Gⱼ,X] = e. No two members X,Y of Sᵢ can
be jointly red. If their joint sign from X to Y is d, sampling Gⱼ
before the pair gives [Gⱼ,X] = d. Sampling Wⱼ after the pair gives
[X,Wⱼ] = 3−d, a contradiction. Also any joint red edge from X in
Sᵢ to a member of Cᵢ has sign e from X, by sampling Gⱼ first.

Use the local assignment of inputs in the main proof. A sink with
ambiguous marks is assigned one of the two inputs. In addition to
the length-two path exclusion there, exclude choice i for the
following two reasons.

* The point has a red neighbour of forced sink input i.
* It has a red neighbour of profile Cᵢ with the wrong sign from the
  point, meaning a sign different from its mark at Wⱼ.

As before, on a sufficiently high region both choices cannot be
excluded at once. A simultaneous sample of an ambiguous point with
the witnessing configurations would contradict the rule for the
point's actual input, using the previous paragraph and the path
argument of the main proof.

Within each assigned input i the sinks are independent. Two forced
sinks cannot be adjacent on a sufficiently high region by the joint
pair argument. Two ambiguous sinks have the same red mark, and the
first additional exclusion treats one of each. Points of profile
Cᵢ are also independent. All remaining red edges in the input have
the sign of the sink's mark at Wⱼ when read from the sink, by the
joint pair argument for forced sinks and the second additional
exclusion for ambiguous ones. Each member of Cᵢ sees just one red
direction within this input if it sees any, since the path rule
prevents it having neighbours of both sink signs. This proves the
block condition on each of the two assigned inputs.

## Ordered hits across the two ends

Continue to assume that each high support is independent on some high
region. Suppose also that **no high region is three-colourable**.
There are no corresponding assumptions at the low end. We get the
following restrictions for every low probe L.

* L has a reciprocal ordered red contact with a high probe.
* Among all high probes jointly red to L, take the family of their
  distinct incoming sets I(H). The very same family is obtained by
  taking only the high probes hitting L in ordered comparison.
* Intersection partitions this family into at most two parts. Within
  each part the sets intersect pairwise. Sets from different parts are
  disjoint. With one part, L itself hits every high probe jointly red
  to it.
* With two parts there are exactly two incoming sets, one in each
  part. L hits all its high joint partners in at least one class.

### A mixed return

Take any joint high and low red pair H,L and a return h < w < l
on this pair. Use W for the middle marginal. There is at least one
high H jointly red to each given L, by taking a conditional high
companion after L. Write m(X) = [X,W] as before. The
[middle bounds and return-sign rule](../../MixedSamples.lean)
apply at both ends. A red mark d forces every high target of sign
d to have mark 4, and every low target of sign d to have mark 3.
This includes companions chosen conditionally after the first sample.
A mark 4 forces a hit on H, and mark 3 a hit on L, by the two
blue sides of the return.

For high X the mark 4 is again equivalent to hitting H. Indeed, there
is some high P of mark 4 by [someAboveMiddle](../../MiddleColour.lean).
If X hits H then it cannot have mark 3, since P would hit X and
both would hit H. A red mark would give a joint red neighbour of X
of mark 4, also impossible. This proves the equivalence. As with the
ordinary returns, for each high Y of mark 3 we have I(H) ⊆ I(Y),
hence equality by the antichain assertion.

There must be such a Y. Otherwise on some high region the mark 3
is absent, mark 4 takes just one colour by independence in H, and
the red marks take two colours. Thus every mixed pair H,L gives a
high Y hitting L with I(Y) = I(H). This proves the first two
restrictions.

### Intersection and signs

Index the resulting family by i, with sets Iᵢ. Choose high Yᵢ hitting
L by sign dᵢ with I(Yᵢ) = Iᵢ. Hitting a class j will mean hitting
one, equivalently every, high probe with incoming set Iⱼ. Two high
probes whose incoming sets intersect cannot hit one another. Indeed
a common hitter and the source of such a hit would form a joint red
pair with a common target.

For each j use a mixed return from Yⱼ to L, with mark mⱼ.
For distinct i,j, if Yᵢ misses class j, then

    mⱼ(Yᵢ) = 3−dᵢ.

Mark 4 would give the missing hit, and 3 would give Iᵢ = Iⱼ.
The red sign dᵢ would put L itself at mark 3 and make it hit itself.

Choose a high companion Zᵢ conditionally at Yᵢ of sign 3−dᵢ.
Every class j different from i is hit by exactly one of Yᵢ,Zᵢ.
Indeed the displayed mark forces Zᵢ to hit each such class missed
by Yᵢ, and these two probes cannot have a common target. Every
ordered target of sign 3−dᵢ from Yᵢ is subject to the same implication.

In particular all the classes other than i whose incoming sets meet
Iᵢ are hit by Zᵢ. This proves transitivity of intersection. For
fixed i all other classes lie in at most two parts, by the partition
between the two hitters Yᵢ,Zᵢ. If i has a peer in its own part,
Zᵢ hits that peer and Yᵢ must hit all classes in other parts.
These form at most one more part.

This leaves the possibility of three singleton parts. In that case
each Yᵢ hits exactly one of the two other classes. A hit on Yⱼ
forces dⱼ = 3−dᵢ and [Yᵢ,Yⱼ] = dⱼ by cyclicity at L. Two of the
three signs agree, say d₀ = d₁. Both Y₀ and Y₁ must hit Y₂.
The ordered target Y₂ therefore has to hit class 1 by the mark
rule at Y₀, and class 0 by the mark rule at Y₁. This contradicts
disjointness.

For a single part take any mixed return H,L. The mark of L cannot be
3 since L misses itself. A red mark would give a conditional high
companion K at L of that sign hitting H. But K is jointly red to L,
so I(K) meets I(H). Thus L has mark 4 and hits H.

For two parts with at least three classes, take i,j distinct in one
part and k in the other. We already know that Yᵢ hits Yₖ. Its
entry is 3−dᵢ, forcing Yₖ to hit class j by the mark rule at Yᵢ.
Varying i and j proves the reciprocal hits and the signs. The choices
of the Y representatives were arbitrary.

### Differences within one part

For distinct i,j in one part and P in Iᵢ outside Iⱼ we have

    [P,Yᵢ] = 3−dᵢ,     mⱼ(P) = dᵢ,     [P,L] = 4.

Indeed I(P) cannot equal Iⱼ, since that would make it intersect
Iᵢ despite P hitting Yᵢ. Hence mⱼ(P) is red. Apply cyclicity to
P,Yᵢ and the middle for j, using mⱼ(Yᵢ) = 3−dᵢ.
The signs on P,Yᵢ,L then preclude a red entry from P to L.

In particular, if there is a single part but the whole family has
empty intersection, all ordered high hits on L have the same sign.
There are at least three classes. For each j the probe Zⱼ hits all
classes except j and must miss j by the empty intersection. Taking
P = Zⱼ in the display shows that every dᵢ with i different from j
equals the same mark mⱼ(Zⱼ). Vary j to conclude.

### Each part has a common hitter

With two parts this follows from the reciprocal hit statement if there
are at least three classes, and from nonemptiness of incoming sets
otherwise. With a single part, suppose the intersection is empty.
Reverse red if necessary so all dᵢ are 1 as just proved.

Fix i. We show that every high X of mark mᵢ(X) = 2 hits L.
Otherwise none of its marks mⱼ can be 3. Nor can it hit any class
j, since a hit at j and miss at i would force mᵢ(X) = 1 by the
difference rule. Thus all its marks are red.

Take a high companion K conditionally at X by sign 2. It hits Yᵢ.
If it misses class j then mⱼ(K) = 1, again by the difference
rule. Now mⱼ(X) cannot be 1 since X,K are jointly red, and it
cannot be 2 since that would force K to hit Yⱼ. Therefore K belongs
to every incoming set of the family, a contradiction.

Consequently all high probes of marks 2 and 3 at this middle hit L
by the same sign 1. This holds for ordinary points on a sufficiently
high region, since any failures arbitrarily high give a high probe
with the failure. Thus the two marks together require just one
colour. Mark 1 takes one colour and mark 4 also takes one on a
sufficiently high region by independence in Yᵢ. This contradicts
the hypothesis on three colours.

In summary, for every low L the family of incoming sets of its joint
high red partners is a union of either one or two parts, each with a
common high hitter and with disjoint sets across parts.

### Two parts force just two classes

In fact if there are two parts each must be a singleton. Suppose i,j
are distinct in the same part and c is in the other. Write U,V,B for
Yᵢ,Yⱼ,Y_c. Reverse red if necessary so U,V hit L by 1 and B by 2.
We have

    [U,B] = [V,B] = 2,    [B,U] = [B,V] = 1,
    mᵢ(V) = mⱼ(U) = 2.

Start with a high probe hitting i but missing j, possible by the
antichain property. Repeatedly take a conditional high companion of
sign 1 at the current probe. These probes alternately hit i and miss
j, then hit j and miss i. Indeed the mark at the missed class is 1
by the difference rule, and neighbours in the sequence cannot have
a common target. Each probe misses c, as it hits i or j. Its mark
at c is either 2 or 3, since 1 would force its successor to hit c.

In each consecutive pair P,Z exactly one has incoming set I_c.
At least one has mark 3 at c since two 2 marks would violate joint
redness. If both had incoming set I_c then U,V would both hit them,
so [U,Z] = [V,Z] = 2 by cycling at the joint pair P,Z of sign 1.
This is impossible, since the marks mᵢ(V) and mⱼ(U) would force
Z to hit both i and j.

Thus, dropping the first term if necessary and interchanging i,j
with U,V if needed, take three consecutive terms P,Z,Q with P,Q
of incoming set I_c and

    P,Q hit i and miss j,    Z hits j and misses i,
    mⱼ(P) = mᵢ(Z) = 1,    m_c(Z) = 2.

Both U and V miss Z. Indeed both hit P and Q, and hitting Z would
require opposite signs to Z from the two joint pairs. Also B misses
Z since B and Z both hit j. We have [U,P] = 1 since sign 2 would
force P to hit j by mⱼ(U).

Use an ordinary return from Z with mark w. Now w(U) is red since
I(U) meets Iⱼ whereas I(Z) is disjoint from Iⱼ. It cannot be 2
since [U,B] = 2 but B misses Z. Therefore w(U) = 1 forces P to
hit Z. Next w(B) is red since I(B) differs from I(Z). It cannot
be 1 since [B,U] = 1 but U misses Z. Thus w(B) = 2.

A conditional high companion C of sign 2 at B now hits Z. It
misses i since B hits i. Also P and C cannot hit one another
since both hit Z. Consequently C misses c and I(C) differs from
Iᵢ, as P hits i. Its mark mᵢ(C) is red, hence 2 since C hits Z
and mᵢ(Z) = 1. This forces [C,Z] = 1 since Z misses i.

Finally m_c(C) cannot be 1 since Z misses c, or 2 since m_c(Z) = 2.
Thus m_c(C) = 3 and I(C) = I_c. But V then hits C, impossible
since both have mark 2 at i. This proves the claim.

### Every low probe has a reciprocal ordered contact

For a single part we already know that L hits all its high joint
partners. For two parts we claim that in at least one of the two
classes, L hits every high joint partner in that class. Since both
classes contain ordered hitters of L, this proves the assertion in
the heading. No relation between the two signs of the reciprocal
ordered hits is asserted.

Denote the two classes by i,j. Choose **arbitrary** joint high
partners of L in these classes and mixed returns from them to L.
Use mᵢ,mⱼ for the resulting marks. The proof for a mixed return
gives the same rules as before. In particular a high X has mark
4 exactly when it hits the class, and mark 3 implies that X belongs
to the class and hits L.

Some high U hitting L misses the other class. Indeed, otherwise
every high X with a mark 3 has a mark 4 on the other coordinate.
The sets of high points of mark 4 on either coordinate each take
one colour on a sufficiently high region. The remaining profiles
are (1,2) and (2,1), since a repeated red mark would give a
conditional high companion hitting both classes. These two profiles
together take just one colour. A joint red pair consisting of one
of each would require opposite signs by cycling at the two middles,
and a pair of the same profile is also impossible. As usual these
finite profile restrictions hold on a sufficiently high region by
sampling any persistent counterexamples. This would give three
colours.

Say U belongs to i and misses j, and reverse red so [U,L] = 1.
Then mⱼ(U) = 2 by the same argument as for the chosen representatives.
Suppose both marks of L are red. Cycling on U,L and the second
middle gives mⱼ(L) = 1. The two marks must differ since otherwise
a conditional high companion at L would hit both classes. Thus
mᵢ(L) = 2.

Choose conditional high companions K,Q at L of signs 2,1 respectively.
Then K hits i and Q hits j. Each is a joint partner, hence necessarily
of class j and i respectively, since a probe misses its own class.
Now mⱼ(K) cannot be 4 since K misses j. It cannot be 1 since K,L
are jointly red with mⱼ(L) = 1. Nor can it be 2 since K hits U
with mⱼ(U) = 2. Therefore it is 3 and K hits L. Cycling on
K,U,L gives [K,L] = 2. But K hits Q, so sampling K before the
joint pair L,Q of sign 1 forces [K,L] = 1.

Consequently at least one of the two marks of L is 4, since mark 3
would give a diagonal hit. Since the two returns were arbitrary and
can be chosen independently, one class has mark 4 at every such
return. This proves the claim by the blue side of the return.

### Internal red edges among the ordered hitters of L

For a single part, suppose high X,Y hit L and are jointly red.
Every class in the family must occur as the class of X or Y.
Indeed both miss any unused class i by intersection, and
mᵢ(X),mᵢ(Y) are then the opposites of [X,L],[Y,L]. Cycling
at L and at the middle gives opposite requirements on the joint sign.

In particular with three or more classes the support of L is
independent on some high region. With two classes in a single part,
all such joint red edges go between classes.
