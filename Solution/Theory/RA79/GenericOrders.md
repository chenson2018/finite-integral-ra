# Independent linear orders and extreme sorts

These are informal arguments about one class of possible constructions
for 79₈₃. They have not been formalized in Lean. They restrict the
orders that can occur near either end of such a construction.

Assume a nonempty representation with finitely many nonempty sorts
and finitely many independent generic total orders. Every finite arrangement
of sorts and total orders occurs. For distinct points the label is a function
of their two sorts and the vector of comparisons. Write f_BC(p) for that
function on sorts B,C, recording the comparisons from B to C. The arguments
need no extension property of the primitive orders over an individual configuration. One may
copy the whole finite configuration when adding an extra point.

## Internal orders

Each sort B is blue internally. Any one comparison vector can hold on all
three forward pairs of a triple, excluding red. Some order must exist,
since otherwise the labels on a pair and its reverse coincide. The set S
of vectors yielding label 3 on B is closed under arbitrary coordinatewise
selection between any two of its elements. Indeed if the two vectors are
placed on the legs of a triangle, the chord admits exactly these selections,
and must be labelled 3. Thus S is a subcube by finite induction. Reversal
exchanges S and its complement, so S has half the cube and fixes just one
coordinate. Denote the corresponding order, oriented to agree with forward
blue, by i(B).

For any C, opposite blue labels f_BC(p)=4 and f_BC(q)=3 require the
corresponding B points to lie respectively above and below the C point in
i(B). Otherwise, with the C point fixed, one could put the first B point
below the second in i(B), giving a blue cycle. In particular flipping a
coordinate other than the internal one cannot switch between blue signs.

## High directions propagate

Say B is high in direction p when f_BC(p) is never 3 for any C. This means
a B point in that direction relative to an old finite sample sees each
sample point in red or as a blue predecessor. By the internal order, p
puts the B point above the sample in i(B).

**If B is high in any direction, every blue successor of any point of B
is above that point in i(B).** To prove it, flip any coordinate j other
than the internal coordinate of B to obtain q. Orient j so p puts B above
and q below. Suppose f_BC(q)=3. Then f_BC(p) must be red by the preceding
paragraph. Reverse red if necessary to take this label to be 1.

Choose x,y of sort C with x above y in j. They are blue comparable.
Demand x < z → y, where < is forward blue and → forward red. Let Z be
the sort of z. Place an extra b of sort B relative to x,y,z according to
p on every coordinate except j. We may use different copies of this
configuration for different placements in j.

* Put b above all three in j. Since b → y and z → y, b,z are blue
  comparable. Hence f_BZ(p)=4 by highness.
* If z lies above y in j, place b between y and z in j. Again b → y
  and z → y. So f_BZ(q) is blue, hence 4 by the no-switch property.
* Now place b strictly between y and x in j, avoiding z. We have z < b,
  by the first bullet if z is below b in j and the second if it is above.
  But b < x < z, impossible.

Thus highness propagates to q. Flip the remaining coordinates successively.
The dual statement holds for low sorts, those admitting a direction where
label 4 is missing. Every blue predecessor of a low point lies below it
in that sort's internal order.

## Availability

For every sort A and either red sign d there is a high sort B with
f_AB(r)=d for some r putting the B point above A in i(B). Indeed take
a point a of A surrounded by a finite sample, with a point of every sort
in every orthant about a. Apply extreme with root a, sign d and forward
blue, testing the whole sample. If b of sort B is obtained, the orthant
opposite b across a contains every sort with the same comparisons from b
as a, giving highness in that direction. The dual holds for low sorts.
Finiteness of sorts is only used here.

If a high sort B and low sort D share the same oriented internal order i,
then every b of B above a point t of D in i satisfies t < b in blue.
Indeed b < t is excluded by highness, and a red pair would require
b < w < t, impossible by highness and lowness. Consequently the availability
statement applied to any low sort requires a high sort of a different
oriented internal order. In particular the model cannot have just one
common oriented internal order, even with arbitrary extra coordinates.
The one-coordinate case with both orientations already follows from
Building.noFerrersCover.

These arguments leave open multiple orders with multiple oriented
internal orders. The propagation argument requires only the mixed witness
request used above, the monochromatic triangle laws, and the no-switch
condition.

## How many orders can occur at one end?

Write H for the union of the high sorts and H_i for those having oriented
internal order i. The following statements hold dually for the low sorts.

* At most three different oriented orders occur in H.
* If at least two occur, H is properly three-colourable in red by a
  colouring constant on each sort. In fact, either H is a union of an
  independent set and a block, or three independent sets whose red edges
  all follow one cyclic orientation of their classes.
* There is a finite test F such that every point high over F belongs to H.
  Conversely any finite induced configuration on H occurs entirely high
  over any prescribed finite test in the generic limit. For the latter
  assertion without the extension property one may copy the test as well.

## Uniqueness and separation

Fix x of sort A and a red sign d. Suppose x sees h of sort B in that
sign, B high and h above x in i(B). By the availability argument above this
is possible for each A,d. Then i(B) depends only on A,d. Indeed suppose
another such choice k of sort C has i(C) different. Realize both patterns
at the same x, putting h above k in i(B) and k above h in i(C). This is
possible because h was above x in its own order, and likewise for k.
If the orders are opposite orientations of the same coordinate, the
requirements agree. Neither forward blue direction between h and k is
possible by propagation. Red contradicts the common sign at x.

In fact this applies whenever the two prescribed patterns allow the
indicated comparisons. Thus if x also sees a high k of different order in
the same sign, h must be above x in i(C), with k below x in i(C).
Otherwise one can make the same forbidden placement.

Call a placement of two high points of different orders *skew* if each
is above the other in its own order. Such a pair is always red. For a
fixed high x of order i, every different order j occurring among high
sorts can be realized at a skew neighbour. Hence there are at most two
such j by uniqueness.

## Three orders

For each high x the two other orders use opposite signs on all skew
pairs at x. Thus every skew pair between two specified order classes
has the same sign, since fixing either endpoint fixes it. All three
classes can be placed simultaneously skew, so the signs form a cycle.
Two high points of the same order cannot be red, for the higher one
would use a sign already taken by another order at the lower one.
Even on a non-skew pair from different classes, any red edge must have
the stated orientation. Insert a point of the third order above both
in its own order and below each in that point's order. The two new
edges are skew, forcing the third when red.

## Two orders

Fix i and j. For each high sort in H_i choose a comparison pattern
making a point of a single fixed sort in H_j skew to it. These patterns
can be chosen identical for all sorts in H_i. Colour each sort in H_i
by the red sign from the H_j point. Any two points of H_i can be tested
against a single H_j point placed according to these patterns, regardless
of their mutual comparisons. Thus every red edge in H_i goes from one
specified colour to the other, so H_i is a block. The same holds for H_j.
If both had red edges, place copies of the two edges with all four
cross pairs skew, by putting the H_i pair above the H_j pair in i
and conversely in j. This would produce a red K4, which is impossible.
Consequently at least one of the blocks is independent.

## Finite test

With n primitive orders choose n+1 finite batches, each containing a
point of every sort. Arrange the batches consecutively in each primitive
order, so their convex hulls are disjoint in each. A point high over
their union avoids the hull of at least one common batch in all orders.
Its comparison vector to that batch is constant and witnesses a high
direction, as required. Conversely place each point of the proposed
configuration above the entire test in its own oriented internal order
by choosing the new configuration in an interval above the test for
each underlying coordinate oriented as demanded (choosing the orientation
arbitrarily if unused). This works because opposite orientations have been
excluded for the converse. Propagation now verifies highness.

## A constraint on every sort when there are three orders

Number the orders cyclically, so skew arrows go from H_i to H_(i+1),
with indices taken modulo three. For any sort A let p(A) and m(A)
be the unique orders of its outgoing and incoming red high contacts
respectively, with the high point above the A point in its own order.
Then

    m(A) = p(A)   or   m(A) = p(A) + 1.

Indeed if the two differ one may choose both contacts simultaneously
skew to one another, as in uniqueness. Their arrow must close a cycle.

Every remaining order j, outside {p(A),m(A)}, has the following property.
For **every** a of A and k in H_j with k above a in j one has a < k in
blue. This follows immediately from propagation and the definition of
p(A),m(A). In particular, if the internal order of A differs from j then
no point of H_j is ever below an A point in blue, by the no-switch argument
applied at both endpoints. This gives at least one entire order class
with the stated domination property for every sort.

## Opposite orientations cannot occur at one end

Suppose B and C are high of orders i and −i. Take b of B above c of C
in i. Every off-diagonal label admits a 3,4 witness, i.e. a common blue
successor w. High propagation implies b <_i w and c <_(−i) w. This is
impossible. Apply blue reversal for low sorts.

Consequently the converse finite-test result above applies to
every finite configuration of high sorts.

## Every blue edge from a high sort to a low sort is aligned

Let B be high of order i and C low of order j. If b < c in blue for
any pair of these sorts, **i = j**, with b <_i c.

Indeed b <_i c and b <_j c by propagation, excluding j = −i. Assume i
and j are different coordinates. By the no-switch argument applied at
both endpoints, if both blue signs occur then reverse blue requires b
above c in both orders. Hence flipping just i (respectively just j) in the
actual vector of b,c cannot give reverse blue since the other order is unchanged,
and cannot give forward blue by propagation. Thus each flip gives a
red sign, say d_i and d_j, read from b to c.

Demand a witness w with labels d_j from b to w and d_i from w to c.
Both red signs may coincide. Then w must be strictly between b,c in i.
Otherwise one could interchange b,c in i alone without changing either
leg, giving the red chord d_i, impossible because a cyclic red triangle
has its chord opposite to both legs. For the same reason w is strictly
between b,c in j.

* Flip the b,w comparison in i alone. The w,c comparison can stay
  unchanged while making the chord d_i, by ordering w <_i c <_i b.
  Thus the new b,w label cannot be red. Since B is high it must be 4.
* Flip the w,c comparison in j alone. With b,w unchanged the chord d_j
  is possible by ordering c <_j b <_j w. Hence the new w,c label is 4
  by lowness of C.

Both changed leg vectors are simultaneously compatible with the
original chord. Order w <_i b <_i c and b <_j c <_j w, retaining every
other comparison. This gives a blue cycle, a contradiction.

Thus in any common pair of different high and low order classes all
blue edges point from low to high. In particular when the sets of high
and low orders are disjoint, no blue edge runs from high to low, and
every return h < w < l from a red high-low pair has an intermediate
point w belonging to neither region.

For an individual return with h of high order i and l of low order j,
a high intermediate w must have order j and a low intermediate w must
have order i. If i and j differ, w cannot be both high and low. Hence
not all sorts can be both high and low. Indeed take a low l and apply
high availability to obtain a red neighbour h above l in the order of
h. The shared-order observation above excludes i = j
in this case. Demand a return from h to l.

## Restrictions on a return between different ends

Let H be a
high sort of order i and L a low sort of order j with i and j on distinct
coordinates. Write h,w,l for points of H,W,L respectively. A pair of sorts
is bidirectional when both blue signs occur between them, in a fixed reading
direction. A red sign on H,L always means the label read from H to L.

**Monotonicity.** On every face obtained by fixing all coordinates except
i and j, red on H,L is upward closed in the two bits h <_i l and h <_j l.
Indeed take a return h < w < l for any red chord. Its first leg increases
in i, its second in j. Thus either or both bits may be set to true while
preserving the two leg vectors. The resulting chord cannot be reverse blue
by the triangle law or forward blue by alignment.

In particular if a red chord occurs at two false bits then the entire
face is red. More generally every red chord entails a red chord with
both bits true.

**Restriction on changing red signs.** Suppose *both* red signs occur
on H,L. Then for every return h < w < l exactly one of the following holds.

* W has order i and H,W is bidirectional. If W,L is unidirectional,
  H,W is blue whenever h <_j w. If W,L is bidirectional, H,W is
  blue whenever i and j disagree on h,w. In either case this blue
  follows i.
* W has order j and W,L is bidirectional. If H,W is unidirectional,
  W,L is blue whenever w <_i l. If H,W is bidirectional, W,L is
  blue whenever i and j disagree on w,l. This blue follows j.

To prove this, let k be the order of W. Seek a single vector p from H
to W such that H,W is red at p and W,L red at the opposite vector −p.
These two fixed patterns can be realized over *any* H,L chord, by
placing w beyond both endpoints in each coordinate. Thus every red
chord must have the same sign by red cyclicity. So no such p exists.

For a unidirectional first leg it suffices to put w below both in i
to force red. For a unidirectional second leg it suffices to put w
above both in j. If both are unidirectional these choices are compatible.
For a bidirectional first leg blue requires agreement of i,k by the
no-switch property. Similarly the second leg requires agreement of j,k
if bidirectional. In particular k cannot be the reverse of the relevant
order. If k uses a third coordinate, put w below both in i, above both
in j and above both in k. This forces red on each leg whether or not
bidirectional. For k on the coordinate of i or j, the only remaining
possibilities apart from the claimed exceptions are a unidirectional
first leg with k on the coordinate of i and bidirectional second leg,
or the dual. In the former case put w below both in i, then choose its
j bit to disagree with k, again forcing red on both legs.

Finally for k=i with a bidirectional first leg, the asserted blue
region is exactly where the second leg at the opposite vector must
be red by the preceding rules. The other case follows dually.

**Consequences.** In the first case if W,L is also bidirectional, the
chord increases in i. Moreover *every* vector increasing in i yields
a red H,L edge. Keep the actual second leg w < l, choose h below w
in i and above w in j, and vary the other coordinates freely. These
first legs are all blue forward and the chords include every vector
increasing in i. The dual gives the j statement in the second case.

In the first case if W,L is unidirectional, every vector increasing in
both i,j yields a red H,L edge, by the same argument with h below w
in both. If the actual chord decreases in i, the second leg decreases
in i too, so every vector increasing in j yields a red H,L edge.
The dual applies in the second case. In particular a two-sign pair
with a chord decreasing in both orders requires a return with one
unidirectional and one bidirectional pair of sorts.

This leaves open the case where each H,L pair uses at most one red
sign, with different pairs providing the different required signs.
The remaining sections give an informal argument excluding one
subcase even when intermediate sorts are allowed.

# A matrix obstruction for one sign per high-low pair

Suppose there is a common comparison vector p,
read from high to low, realizing a red edge of every sign occurring on
each high-low pair of sorts. In particular only one red sign occurs on
each such pair that admits red. For example, suppose there are two primitive
orders, all high sorts use i and all low sorts use j on the other
coordinate. If each high-low pair admits at most one red sign,
monotonicity gives the common vector increasing in i and j.

Write a matrix with high rows and low columns, and symbols +,−,0
for forward red, reverse red and blue at p. A zero means the entire
sort pair is blue. Every row and every column has both signs by
availability. Form directed graphs within each end on sorts, recording
a directed edge if that red direction ever occurs. Both graphs have
positive in- and out-degree everywhere, again by availability.

If A → B in the row graph, the only possible pair of nonzero entries
in a common column is (−,+). Indeed place the low point in direction p
from both endpoints of the red edge and use red cyclicity. Thus the
+ entries of A force zeros of B and the − entries of B force zeros
of A. The column version follows by transposing and reversing signs.

Hence every row and every column has a zero, giving at least three
sorts at each end.

## Equality at one end

Suppose there are exactly three rows. Each column contains one of
each symbol. Every pair of rows shares a nonzero column, since the
remaining row has a zero somewhere. Thus the row graph has no digon.
Positive in- and out-degree make it a directed three-cycle, say
A₀ → A₁ → A₂ → A₀. Group columns by the row of their zero to obtain
three nonempty classes B₀,B₁,B₂. Subscripts are taken modulo three.

The rule for adjacent rows forces Aᵢ → Bᵢ₊₁ and Bᵢ₋₁ → Aᵢ on
all red cross pairs. In particular columns in one group are identical,
so their sorts form an independent set. The shared nonzero row for
two columns of different groups forces every red arrow between them
to follow Bᵢ → Bᵢ₊₁. Thus the whole union of the ends has a cyclic
three-colouring with classes Aᵢ ∪ Bᵢ. The same conclusion holds with
the ends exchanged.

## When both ends have size three and there are only two orders

Assume the two-coordinate case above with exactly three sorts on each
side. Write Bᵢ also for its unique sort. For a≠b, the red support of
Aₐ,B_b contains every vector except possibly (−,−), using signs now
for the comparisons in i,j. Indeed each B_b has to obtain both signed
high contacts above it in i, hence one from each other index. Likewise
each Aₐ needs low contacts below it in j of both signs. Apply
monotonicity. Call an off-diagonal pair partial if it is blue at (−,−).

If A₀,A₁ have any blue edge then at least two off-diagonal pairs
are partial. More precisely they include either (0,1) and (0,2),
or (1,0) and (1,2).

Indeed demand a witness x → w → y on that blue edge, with x in A₀,
y in A₁. Choose low contacts of w of both red signs. For any contact
z in B_b, combine its vector from w separately with the vectors from
x and y to w. These three legs may all be prescribed simultaneously
on a fresh copy. Whenever a red triangle would have the wrong signs,
the corresponding endpoint to z pair must be partial if off-diagonal,
and *both* leg vectors read along endpoint,w,z must be (−,−).
Otherwise one could arrange the chord to increase in at least one
coordinate, making it red.

* If b=0 then (1,0) is partial, since y receives arrows from w and B₀.
* If b=1 then (0,1) is partial, since x sends arrows to w and B₁.
* If b=2 and w → z, then (1,2) is partial since y → z would be
  incompatible with w → y and w → z. If z → w then (0,2) is partial.

All contacts use (−,−) from w to z, so they use different columns for
opposite signs. The two partial pairs cannot have different first
indices. Otherwise both x,w and y,w have vector (−,−), so x,y can
have arbitrary mutual comparisons, contradicting A₀ → A₁.

Consequently the two partial pairs actually share one row, and at
least one of x,w and y,w has vector (−,−). The column-dual holds.
In particular, if every off-diagonal cross pair is completely red then
every pair of different sorts at the same end is completely red too.

With extra coordinates the monotonicity argument only works on each
face separately. It does not supply a common vector across faces.

## If no off-diagonal pair is partial

In this special case the six endpoint sorts form a completely red
cyclic triangle of classes with blue inside each class. For any sort
W whatsoever the set of endpoint classes to which W has some red
contact is either

* a singleton, with both red signs to each of Aᵢ and Bᵢ, or
* two classes (a double), with all red contacts oriented as though W belonged
  to the omitted third class. Both endpoint sorts of each of the
  two classes have red contacts to W.

Indeed two contacts at W to distinct classes can be placed together.
The cross edge is red with fixed orientation, forcing both contact
signs and excluding a third class. Availability at W now gives all
the assertions. The singleton alternative is necessary at every
index by demanding a red two-step path between distinct points of Aᵢ.
The intermediate sort needs both red signs to that class.

# No completely red cyclic ends in the two-order case

Assume the hypotheses of the preceding special case. There are just two
underlying coordinates i,j, all high sorts A₀,A₁,A₂ use i and all low
sorts B₀,B₁,B₂ use j. Between different indices all endpoint pairs are
red, oriented by the cyclic order. Within an index all are blue.
Use the classification into singletons and doubles above.
Comparison vectors here are read from a point to the other point, so
(−,+) means the other point lies below it in i and above it in j.

## Doubles

A double D is either completely red to the two classes it contacts, or
for *every* index k there is some blue vector to Aₖ with Aₖ above D
in i and some blue vector to Bₖ with Bₖ below D in j.

Indeed, suppose a pair d,x is blue with x an endpoint in a contacted
class. Reverse red as needed so that D sends to this class on all red
contacts. Demand d → v → x. The sort V of v is either a singleton of
that class or a double of the same type as D, since it sends to x.
For any endpoint sort E, D and V cannot have red contacts to E at a
common comparison vector if D sends to E. Place E in that direction
beyond both d,v to see this. This excludes the singleton, which has
both vectors with A above in i red by availability of both signs.
For the same-type double, common red vectors are forbidden at both
contacted classes since the two signs at E would coincide. Now apply
availability at V for each sign at each end. The omitted index is
automatic.

## Returns

Take h of A₀ above b of B₁ in both orders. Demand h < w < b in blue.
The sort W cannot be a complete double since at most one index is
omitted. For a partial double W, the preceding observation gives
blue vectors W < A₀ and B₁ < W by propagation. Thus both pairs are
bidirectional. By no-switch, both blue legs increase in the internal
order of W. That order cannot be −i or −j, since the first leg also
increases in i and the second also increases in j by propagation.
Neither i nor j is possible since h is above b in both.

The same bidirectional argument excludes a singleton contacting the
third index. By reversing blue, interchanging ends and renaming
indices if necessary, suppose W is a singleton contacting index 0.
Since W,B₁ are entirely blue with both directions, W uses j and w < b
forces w below b in j. Thus h is above w in j. Also h is below w in
i by high propagation. The vector from w to h is (−,+).

## The singleton

By availability at W both vectors to A₀ with A₀ above in i give
opposite red signs, distinguished by j. Both vectors to B₀ with B₀
below in j give opposite signs distinguished by i. Reverse red so W
receives from B₀ on the side above W in i.

Demand w → v → h on the blue edge w,h. Then V contacts index 0.
It cannot be a singleton there, since placing A₀ above w,v in i
on the side in j where W sends gives w sending to both v and A₀
with v,A₀ red. Thus V is a double sending to index 0.

For **any** red edge between W and this V the following hold.

* Its orientation must be W → V. Put A₀ above both in i and in the
  j direction of a high contact of V beyond both. Then V sends to
  A₀ and W must receive from A₀, forcing W → V.
* V is above W in i. Take a low contact of V to B₀, placing B₀
  below both in j. Its i direction from V must be positive by placing
  B₀ beyond both in i, since W must receive. If V were below W in i
  we could put B₀ between them and W would send, impossible.

Now place v' of V at vector (−,+) from w. The double V is partial
by the high contact restriction just proved (a high contact on the
side where W sends would let W send to both V and A₀). Hence there is
a blue vector from V to A₀ with A₀ above V in i, and a blue vector
from V to B₁ with B₁ below V in j. They give V < A₀ and B₁ < V.

* Place h' of A₀ between v' and w in i and above w in j on the
  required j side of v'. This gives v' < h' < w since the vector from
  w to h' is (−,+).
* Place b' of B₁ between w and v' in j on the required i side of
  v'. Then w < b' < v' since W,B₁ are entirely blue ordered by j.

These two paths exclude both blue directions on w,v', but its vector
is (−,+), contradicting the red restriction. This proves impossibility.

# Partial cross pairs

Continue with two primitive orders and exactly three sorts at each
end, one red sign per nonempty high-low pair of red supports. Assume
all pairs of different high indices are completely red and likewise
at the low end. The preceding argument handled the case of no partial
cross pair. First we reduce this complete case to a full
row of partial pairs. Then we exclude such a row even when the ends
are incomplete.

## Witnesses on partial pairs

After renaming and reversing red as needed suppose A₀ → B₁ is
partial. Take a blue pair a,b in A₀,B₁ with vector (−,−) from a.
Demand a → w → b. Every A₀ → W contact is at vector (+,+) from W
and every W → B₁ contact at (−,−) from W. Indeed the chord of any
such path has to be blue, so both legs have to decrease in both
coordinates. There can be no contact of the opposite sign with
either endpoint sort. Combining it with the other leg would also
require a blue chord, forcing the already occupied vector.

Within the high end, a sort with a red contact to two classes has to
take the role of the third in every red triangle, by complete redness
between classes. Apply availability at W. The opposite high contact
must be W → A₂ and there are no others besides A₀ → W. Likewise
the remaining low contact is B₂ → W. Combining W → A₂ with W → B₁
forces all A₂ contacts at (+,+) from W, since a red chord is
impossible and off-diagonal cross blue requires both steps decreasing.
Similarly B₂ → W combined with A₀ → W forces all B₂ contacts at
(−,−) from W.

In particular (0,2),(2,1) are partial whenever (0,1) is. Repeating
with renamed classes and reversing red if needed forces **all six**
off-diagonal pairs partial.

## Excluding a full row of partial pairs

Drop internal completeness. By the earlier reduction, any blue pair
between distinct indices at one end forces a full row or column of
partial off-diagonal pairs. By duality take the row case and call
it A₀. This also covers complete ends with any partial pair.

Label the other indices so some red pair has B₁ above B₂ in i.
Such a red pair exists by availability of both red signs at the low
end and the cyclic orientation. Reverse red if needed so the indices
cycle 0 → 1 → 2 → 0. The restriction on the *two endpoint sorts*
of a partial-pair path witness above uses only the cross rule and
therefore still holds.

Demand h < w < b for h in A₀ above b in B₁ in i and below it in j.
The chord is red. By propagation h is below w in i and b is above
w in j. So b has vector (−,+) from w. An A₀ point at (−,+) from
w cannot precede w in blue. If it did, move it above b in both
orders while keeping its vector from w. Then b precedes it in blue
by the partial-pair rule, giving a blue cycle. Thus h has vector
(−,−) from w. An A₀ point at (−,+) from w also cannot follow w
in blue, by no-switch in the internal coordinate i of A₀. Hence
**the A₀ contact at (−,+) from W is red**.

Consider a sort D with blue contacts to A₀ and B₁ at (+,−) from D.
Place d at (−,+) from w. Then d,w must be red.

* Place a point of A₀ between d,w in i and below both in j.
  High propagation and the original h vector give d < A₀ < w.
* Place a point of B₁ between d,w in i and between w,d in j.
  The original b vector and low propagation give w < B₁ < d.

Each path excludes one blue direction. Two choices of D meet this
test. First take a red path A₀ → D → B₁ on a blue pair. The only
red contacts to those sorts are at (+,+) and (−,−) respectively.
Second take B₂ → D → A₀ on a blue pair, again using partiality.
The A₀ contact is blue at (+,−). If B₁ were red there, it would
have to send to D. Indeed D → B₁ and D → A₀ would forbid placing
A₀ below B₁ in i, which gives a red cross chord. But B₁ → D and
B₂ → D would make every B₁ above B₂ in i blue to B₂. Place D
between them in i and above both in j to see this. That contradicts
the choice of indices.

Finally place an A₀ point between d,w in i and above both in j.
Its vector is (−,+) from W and (+,+) from D. Choose the D witness
whose red sign here agrees with that at W. This makes d,w nonred
by a common source or target, contrary to the two paths.

Thus the two-order construction with exactly three sorts at each
end and at most one red sign per high-low pair is impossible. This
argument allows additional sorts outside the ends. It does not
settle the unrestricted representation problem.
