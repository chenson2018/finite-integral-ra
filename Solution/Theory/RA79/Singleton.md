# Can one vertex account for the fourth colour?

No. [RobustFour.lean](RobustFour.lean) proves `noOffPoint` and its
finite version `catalogRobustFour`. One finite subgraph still requires
at least four colours after any single point deletion. All the
arguments below, including the finite elimination, are checked by
Lean. This extends the
[three-colour proof](README.md#excluding-a-proper-three-colouring).

Suppose deleting a point e leaves a proper three-colouring of the red
graph of a representation of 79₈₃. Call all other points ordinary.

Write x < y for forward blue. The sign at x of a red edge xy is
its label from x, either 1 or 2. The opposite sign to d is 3 − d.
A block has at most one red sign at each of its points internally.
Every red neighbourhood is a block, since all red triangles are cyclic.

## Signed contacts

The main lemma is in [OffPoint.lean](OffPoint.lean).

Every ordinary point x sees both red signs in each other ordinary
colour (`OffPoint.signed`). First, only finitely many points outside
a colour i can miss a sign to i. Such a sign is confined to the third
colour and e, so apply `finiteSide` with that colour as block and
exception set {e} (`OffPoint.few`).

Suppose x of colour r misses sign d to i, and write j for the remaining
colour. Then x is red to all of j. Indeed, for any blue pair x,y with
y of colour j, ask for common red neighbours with sign d at x and
the two different signs at y. Both would have to be e. Now each
i-neighbour of x in red misses a sign to j inside the block N(x).
There are only finitely many such i-neighbours. Applying the same
deduction to each, it has only finitely many red neighbours in j.
Avoid these finite sets and e when choosing fresh red neighbours
of x of both signs by `extreme`. Both must have colour j. The cyclic
completion of each edge must use e, since an ordinary completion would
be an excluded i-neighbour adjacent to the new point. This demands
opposite signs on the same edge xe.

Several consequences will be useful.

* There is a red contact from e to each colour, since otherwise e could
  be recoloured, contradicting `noProperThree`. There is also a blue
  contact to each colour. If e were red to all of i, a red neighbour
  of e of another colour would see both signs to i in N(e).
  Each sign at e reaches at least two colours by `fullSign` in
  [Signed.lean](Signed.lean), since confinement to one independent
  colour forces the whole colour to have that sign. Thus some colour
  sees both signs from e.
* Each ordinary x has a blue contact to each other ordinary colour i.
  Take z of the third colour with z → x and y of colour i with z → y.
  Then xy is blue. This is the argument of `eitherWay`.
* Each ordinary x has an ordinary blue successor outside its own
  colour. Otherwise use `blueOutside` for the block {e} to get a
  successor u in its own colour. By `bracket` there are successors
  of x red to u with either sign. Both would have to be e. Reverse
  blue for the predecessor statement.

## Excluding three different colours in a return

A return has h < w < l and hl red, with h high and l low over a
finite test. Each tested point is below h or red to it, and above l
or red to it. All three return points lie outside the test. Include
e in the test throughout.

Suppose returns with three different colours exist over arbitrarily
large tests, meaning over every prescribed finite sample. Fix a
recurring choice of the colours and red sign by finite pigeonhole,
rename the colours of h,l,w as 0,1,2 and if needed reverse blue and
interchange the two extremes to get l → h. As in
[OffRows.lean](OffRows.lean), take a cofinal ultrafilter
on finite tests. This fixes the row (a,b,c) of outgoing labels from
every point to h,l,w respectively. Any finite collection of these
rows occurs simultaneously on a test containing the points. Thus

* a belongs to {1,2,3}, b to {1,2,4} and c to {1,2,3,4}.
* The triangle table allows (a,2,b), (a,3,c) and (c,3,b), where
  (p,q,d) means the product of p and q contains d.
* For an ordinary point the coordinate indexed by its colour is blue.

The sets c = 3 and c = 4 are blocks. On any finite test they are
respectively red to l and h by `Return.sides`. No forward blue edge
runs from the second set to the first, by the blue triangle at w.
Therefore `separatorAway` in [Star.lean](Star.lean) gives an ordinary
red edge inside the wall c ∈ {1,2}.

The Lean argument [OffTable.lean](OffTable.lean) proves the resulting
finite constraint `OffPoint.RowCheck`. Here is a separate way to run
the calculation from the repository root.

```sh
python3 Solution/Theory/RA79/singleton_rainbow.py
```

[The program](singleton_rainbow.py) maintains possible labelled edges
between types. It includes the identity loop for each actual point.
For a proposed edge of label d and every required product (p,q,d)
with nonidentity factors there must be a witness type reached by p
from the first endpoint and the converse of q from the second.
Remove unsupported edges and edges whose endpoints have lost their
loops until nothing changes. Inductively, every actual edge survives
because its actual witnesses survive the preceding round.

1. Start with rows, requiring compatibility of each label with the
   triangle at each coordinate. Twelve rows retain their loops.
2. For each possible row of e, distinguish e and refine each ordinary
   row by the colour and the label to e. Check the triangle at e and
   proper colouring. Collect the remaining directed red edges inside
   the ordinary wall.
3. For each possible endpoint type, fix a point P of that type and
   refine every type by the label **from P**. Check the triangle at P
   and repeat the witness test. If a candidate edge occurred with P
   as endpoint, the refined type of its other endpoint would still
   have a loop. Discard the candidate when that loop disappears.

For every choice of the exceptional row the candidate list becomes
empty. This contradicts the ordinary wall edge. Hence on a sufficiently
large test w always shares a colour with one of h,l.

### What the kernel checks

[OffTableCheck.lean](OffTableCheck.lean) represents sets of possible
target types by bit masks. Its invariant `Supports` says that every
actual edge occurs in the corresponding mask. Each deletion checks a
required product against the cycle table and checks that the two
masks for witnesses have empty intersection. The proof of
`Supports.remove` invokes the representation witness axiom to show
that no actual edge is lost. The checker also verifies expansion by
the label from a fixed point (`Supports.expand`).

[OffTableData.lean](OffTableData.lean) contains the deletion sequences.
The kernel calculation starts with 18 rows and groups the surviving
possibilities for e according to its middle label, merging 1 and 2.
It uses 19 types after adding colours and the exception, then refines
first at e and then at a candidate endpoint. Only deletions needed to
exclude all ordinary wall edges need to be recorded. The kernel checks
the start masks, the coverage of the three groups, the effect of each
sequence and the absence of a surviving edge. No Python run is
required for the Lean build.

To verify regeneration from this directory, run

```sh
python3 -B generate_off_table.py | cmp - OffTableData.lean
```

## Passing to a stable cut

[OffColours.lean](OffColours.lean) and [OffExtremes.lean](OffExtremes.lean)
adapt the cut construction and reuse the classification in
[Profiles.lean](Profiles.lean).
Keep e in the large test G defining low and high points. Use only
ordinary points in the smaller test F for colours. When enlarging a
test put the requested ordinary points in F and include e in G.

Here are the adjustments to that construction.

* The ordinary version of `colourTest` uses the two signed contacts
  proved above. If a middle could be red to all tested points of
  some colour on arbitrarily large tests, fix that colour and take
  a limit as before. The ordinary wall edge given by `separatorAway`
  would have both endpoints of this colour by `colourTest`, impossible.
  Thus one finite test suffices for `middleMisses`.
* As in `returnColours`, the extreme of the middle's colour is mixed
  (red contacts in both other colours on F). The other is pure
  (red precisely to the middle's colour on F, called its target).
  The proof of `colourCuts` uses only ordinary test points for the
  target and the barrier. A low pure point targeting i has no blue
  successor in i and no red neighbour among other ordinary colours
  lacking such a successor. The high conclusion reverses blue.
* All extremes are ordinary. Opposite extremes are ordered low to
  high whenever blue. A pure point is red to exactly the opposite
  extremes of its target colour. Every extreme has neighbours of
  either red sign on the opposite side over any larger test, by
  `extreme`. Thus mixed points require the opposite side to target
  their colour. The profile classification uses only these facts
  and ordinary signed contacts. Choose a stable cut so every profile
  (colour,target) present on a side recurs over arbitrarily large
  tests, as in [OffExits.lean](OffExits.lean).

Orient blue so the side being discussed is low. Let Eᵢ consist of
ordinary points outside colour i with a blue successor of colour i.
For a low target i both Eᵢ and its barrier (the remaining ordinary
points outside i) are blocks by the same finite tests as in
`exitBlock` and `barrierBlock`. Apply `separatorAway` to colour i,
the barrier and Eᵢ ∪ {e}. The ordinary edge in Eᵢ and signed contacts
give a barrier point of each other colour as in `barrierExists`.

If i,j are targets, a blue path of colours i,j,i is impossible
whenever one of the first two vertices is blue to e. Ask for a
common red neighbour of these two with the missing signs in Eⱼ and
Eᵢ respectively. It cannot be e. It has the third colour and cannot
exit to either i or j, contradicting the ordinary successor property.

Up to reversing blue and relabelling colours, two of the three
profile cases now close as in [Four.lean](Four.lean).

* If all colours are low targets, choose a target j seeing both signs
  from e and a profile (r,j). Take a barrier point of the remaining
  colour i for target j. It must exit to r. Choose a recurring pure
  point of profile (r,j) over this point and both signed contacts
  of e in j. It is blue to e since it sees both contacts in red.
  It sends blue to the barrier point, giving the forbidden r,i,r path.
* If the low profiles are (j,i),(r,j) and the high profile is (r,i),
  take a point of colour r in the barrier for i. It exits to j.
  Its low red neighbours cannot be pure of colour r by properness
  or pure targeting i by isolation. They are mixed of colour i and
  exit to j, since a high mixed point of colour j exists and two
  opposite mixed points are blue. Both signs occur, violating the
  block Eⱼ.

## The remaining four profiles

The profiles on each side are (r,i) and (r,j). Work first in either
orientation of blue. Write I for the i points in Eⱼ and J for the j
points in Eᵢ. Low mixed points of colours i,j lie in I,J respectively,
by comparison with high mixed points. Both classes are nonempty.

All red contacts at members of I inside Eⱼ have one common sign Dᵢ.
Indeed a recurring low pure r targeting i is red to any two given
members simultaneously and belongs to Eⱼ. Apply the block property
there and at the two members. Likewise obtain Dⱼ on J inside Eᵢ.
Call a member of I bad if its sign to e is opposite Dᵢ, and similarly
for J. A blue comparison between I and J requires **both** points
to be bad. Demand a common red neighbour with the two opposite
signs. An ordinary witness would be r with neither exit, so e must
supply both signs.

### The signs agree in each orientation

See [OffSigns.lean](OffSigns.lean), in particular `Cut.agree`.

If Dᵢ and Dⱼ differ, every x in I is red to e. Take a high pure r
targeting j over x, say h. Then x < h and h belongs to the reverse
exit block for i. As in `conflict`, use `outsideBlock` to choose v
red to h outside this reverse block, with sign Dᵢ at x on xv.
If v is ordinary it has colour j and belongs to J by the blue
contact to i. Complete xv cyclically by t. If t too is ordinary,
it has colour r. The sign from x to t is opposite Dᵢ and that from
v to t is Dᵢ, opposite Dⱼ. Neither exit is available to t. Thus v
or t equals e, proving the claim. The same holds for J.

If the signs agree, no r can exit to both i and j. Otherwise its
low red neighbours are mixed i or j, hence belong to I or J. They
all see it with the same sign, contradicting the availability of
both signs among low neighbours.

Now suppose the signs differ in one orientation. In the reverse
orientation every member of i or j blue to e is in the corresponding
exit class, since it has a blue contact to the other colour. Such
points exist in both colours, so the reverse signs must agree.
Choose two such points, one in each colour, with one above e in
the original direction, using `blueOutside` for colour r. Their
common successor in the original direction cannot be e. In the
reverse direction it is a common predecessor. It cannot have
colour i or j since it would belong to the corresponding exit
class and be blue to a nonbad member of the other class. Nor can
it be r, since the reverse signs agree. This proves agreement
in both orientations.

### A whole class is bad

This step is proved in [OffBad.lean](OffBad.lean).

In each orientation either all I or all J are bad. Suppose both
have a nonbad member. Then any low mixed point must be bad.
Otherwise pair it with a nonbad point of the other class. Their
common blue predecessor cannot have any ordinary colour by the
preceding argument, and cannot be e because the low point is
tested against e.

Fix a low mixed i point x. Enlarge the cut to test x and all the
ordinary points of the previous G. Take a new low red neighbour y
with sign at x opposite the common sign. If y has colour r, it
must be pure. A mixed r would require a profile targeting r on
the opposite side, which would restrict to the old cut. Its
target must be i since x is tested. Hence y exits to j, impossible
by the sign at x. Thus y is a low mixed j in the old cut. Now x
and y are both bad with equal signs to e, impossible on a red edge.

Since each colour has a blue contact to e and each ordinary point
has a blue contact to each other colour, the same class cannot be
entirely bad in both directions. Rename i,j so all I are bad in
the low direction and all J in the high direction. Write D,U for
the respective common signs.

### The last two exits

See [OffLast.lean](OffLast.lean), in particular `Cut.last`.

Each r exits to exactly one of i,j in each orientation, and the
choices differ. Call it type B if it exits to i low and j high.
Every such point b is blue to e. To see this, choose x of colour i
with sign opposite U to b, and y of colour j with sign opposite D
to b. Then x cannot exit high to j, and y cannot exit low to i.
So x belongs to low I and y to high J. The signs along b,x,e are
U and the opposite of D, while those along b,y,e are D and the
opposite of U. If be were red, cyclicity would force D and U to
differ and the sign from b to e to equal both.

Every low pure r targeting j is type B by isolation and the ordinary
exit property. Thus e has no blue successor z of colour j. Indeed,
if e < z, the proof that Eⱼ is a block extends to include e. Choose
a recurring low pure p targeting j over any finite sample of exits,
their witnesses, z and e. In its return h < w < p, the tested j
points are below w by `returnPoint`, so z < w. Also p < e since p
is type B. If ew were blue, e < z < w would force e < w and hence
e < p. Thus e is red to w along with the tested exits. This proves
the extended block property. But a member of low I has sign D to
a suitable low pure r targeting i inside Eⱼ, and opposite D to e.

Finally take a low pure r point b targeting j. Use `bracket` to obtain
t with e < t and sign opposite U from t to b. This requires only
b ≠ e. Since e has no successor in j, and t is red to b, t has
colour i. Being blue to e, it cannot belong to low I. Thus it exits
high to j, as does b, contradicting the sign U at t. This exhausts
the profiles. [OffBad.lean](OffBad.lean) combines the three cases
in `OffPoint.impossible`.
