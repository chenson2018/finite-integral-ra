# Every reciprocal endpoint has a separated partner

Assume no high region and no low region has a proper three-colouring
of its red graph. **Each endpoint of every reciprocal mixed pair
then belongs to some separated pair.** The partners in these two
separated pairs need not be the original ones.

Fix a high probe H and a low probe N with both
ordered comparisons red. Suppose **no low probe is separated from H**
by any nonprincipal column. Sampling the left argument first, we
may write

    [H,N] = −,    [N,H] = +.

Indeed [equal signs give separation](../parallel/README.md).
The following restrictions are necessary.

1. H sends only the sign − in ordered hits to low probes.
2. Take any positive conditional low companion L at H, and any
   negative conditional high companion K at N. Then

       [H,L] = >,    [L,H] = −,    [L,N] = +,    [N,L] = −
       [H,K] = +,    [K,H] = −,    [K,N] = +,    [N,K] = −.

   Thus H,K,N form a cyclic red triangle in every sampling order.
3. Take any mixed returns H,W,L and K,T,N on the indicated
   conditional contacts, and a mixed return H,V,N on the reciprocal
   pair. Then

       [H,W] = −,    [L,W] = >,    [N,W] = <
       [H,V] = <,    [L,V] = <,    [N,V] = −
       [K,T] = <,    [N,T] = >.

   In particular K and N are separated by T.

The claims hold with the ends interchanged. The first claim only
needs the high-end colouring assumption.

## Proof

We use the [red mark theorem](active.md) at H. On **any** return
over an ordered low target of H, its own mark must be <. Indeed
a red mark forces separation or a three-colourable high region,
and mark > would imply that H hits itself.

We repeatedly use the following consequence of the colouring
assumptions. Take three classes of end probes defined using
comparisons to fixed columns sampled last. If they cover that end,
some class contains a joint red pair. Otherwise choosing the first
applicable class would give a proper three-colouring of a region
at that end by the ultrafilter argument in [active.md](active.md).
In particular, for a fixed high H, there is a joint red pair of
high probes both missing H, since each signed class to H is
independent by sampling H last.

The [checks](unpaired.py) use H,L,W,N,V,K,T at indices 0 through 6.
In each test impose the comparisons of the relevant contacts,
the joint blue sides of all three returns and the conditional rules
for H to L positive, H to N negative and N to K negative. A fixed
ordered target can serve as a conditional companion of that sign.
Only the joint blue sides of a return and the general mark and
overlap rules use its actual coupling. In particular none of
these tests requires a specific joint sign in the return between
reciprocal probes. Rule out every column separating H from any low
probe of the configuration.

### One sign

For the first test only, reverse red and name the given reciprocal
target L. Thus [H,L] = + and [L,H] = −. Suppose there is a low
N with [H,N] = −. Both marks of H at W,V are <. Take high probes
7,8 both missing H with a joint positive comparison from 7 to 8.
Add positive high companions at L and N. The test `sign` gives a
contradiction.

### Missing the positive companion

Return to the original names and signs. Take L,K and the returns
as in the statement. Suppose [H,L] is red, so it is − by the first
test. Both marks of H at W,V are <. There can be no low probe
marked > at V, since V would separate it from H.

On the low end the class marked < at V is bipartite by its sign
to N. Indeed every probe in it hits N by sampling it before V,N
on their coupled blue side. Therefore both the class marked < and
the class marked red at V contain joint red pairs. Otherwise the
other class could be split by sign to N or V, giving three colours.
Take those pairs at 7,8 and 9,10 respectively, oriented positive.
The latter pair must have marks −,+ by sampling V last. Add both
companions at L and K, a positive one at 9 and a negative one at 10.
The test `miss` gives a contradiction.

### The triangle and its marks

Now [H,L] = >. This rules out [H,W] = < by sampling H before the
joint side W,L. Mark > is impossible as H misses itself, and mark +
would force L to be marked < and hence hit itself. So [H,W] = −.
As before [H,V] = <.

Take high probes 7,8 both missing H with a joint positive edge.
Take another joint positive edge of high probes 9,10 such that
neither sends sign − to H or to K. Such a pair exists because
the two classes sending − to H and K respectively are independent.
Add a positive high companion at L and both low companions at K.
Deny the remaining entries claimed in the two tables.
The test `triangle` gives a contradiction.

### The ordinary witness that excludes the triangle

The last check, `finish`, uses just the seven probes H,L,W,N,V,K,T,
the forced comparisons above, and the same general rules. It denies
the conjunction

    [K,W] = >,    [K,V] = >,    [W,V] = +.

Three unit propagation deductions and a final conflict verify this
conjunction. Now take n sampled from N followed by k from K with
the prescribed negative label from n to k. Require the generic labels
from n to H,V and from k to W,V. These are finitely many conditions on
each sample. Because the edge n,k is red, there must be an ordinary z
with n → z positive in red and k < z in blue. This is a permitted
triangle with two red sides and one blue side.

* Since [n,H] is positive, z misses H by cyclicity. Thus z cannot
  have mark > at either W or V. It would hit H by sampling the
  corresponding joint blue side H,W or H,V after z.
* Since k is above W and V, z cannot be below either. For example
  z < W would give a blue cycle k < z < w < k on sampling w from W.
  Hence both marks of z are red.
* Since [n,V] is negative and n → z positive, [z,V] is positive.
  This contradicts [W,V] positive by sampling z,W,V in that order.
  Two edges entering the last point of a red triangle would have
  the same sign.

[TwoMiddles.lean](../../TwoMiddles.lean) proves the last obstruction
in either blue direction and with either naming of the red signs.

This proves the assertion for H. Reverse blue to obtain it for N.

## Verification

Run `python3 -B unpaired.py` using standard Python. The checker
uses the [sampling rules](../alignment/crossing.md) with overlap
on probe rows. Each additional companion is on the opposite end
from its parent and has its own return. Tuples in `extra` are
ordinary witnesses at a joint blue side as in the
[active probe checks](active.md). The [certificate](unpaired.json.gz)
supplies untrusted clause selections and additional deductions.
The [replay](../matching/octahedron.py) checks them by unit
propagation. The counts are generated, selected and additional
clauses.

    sign 40664 923 454
    miss 186324 936 494
    triangle 74059 752 383
    finish 5306 5306 3
