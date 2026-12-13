# Six rectangles contain the possible variation of red signs

In the [finite table across the ends](reciprocity.md) merge classes
with equal sets of red neighbours. Mark a high class and a low
class together if they carry a pair of probes with both red signs
possible in joint samples. Below, such a pair of probes is called
**ambiguous**.

* The marked pairs of classes form an **induced matching**. They
  share no endpoints, and the two cross comparisons between
  any two distinct marked pairs are blue.
* There are **at most six** marked pairs.
* After enlarging the extreme tests, all cells outside those
  rectangles admit a simultaneous finite subdivision giving
  **constant labels**, including the signs of the red edges.

Thus the part of the table left without a fixed red direction
is contained in at most six products of a high blue chain and
a low blue chain. Each product admits a bounded blue chain of common
middle points as below. The bound counts the original marked rectangles,
before their sides are subdivided for comparisons with other
classes.

## Partners and ambiguity

Call two opposite-end probes partners if they are red in some
joint sample. By [reciprocity](reciprocity.md) they then have a red
rectangle, both ordered comparisons are red and there is a separator.
For a probe X let N(X) be the set of its partners. All arguments
apply on reversing the ends, with the two blue signs exchanged.

Let H,L be ambiguous, H high and L low. This includes
[parallel pairs](../parallel/README.md) since the two sampling
orders then give opposite red signs from H to L. No ordinary point
can hit both H,L, by sampling it before the two joint comparisons.
The same holds for an ordered probe row. They also cannot have
a common ordered red target, by taking it last.

**Independence.** For every high K in N(L), there is no joint red
comparison between H and K. Indeed let A in K and B in L be sets
forming a red rectangle. In a joint red comparison of H to K
in sign d, the set of h sending d to at least one k in A
would belong to H. Every such h must send −d to every l in B,
by the red triangle law. This contradicts ambiguity.

**Inheritance of a separating mark.** Suppose T separates K,L,
so [K,T] = < and [L,T] = >, where brackets sample the first
probe before the second. Then [H,T] = <. In fact H misses K
by independence, ruling out >. If [H,T] is a red sign d, take
a conditional low companion D of H in sign d. The joint comparison
makes D a partner of H. The [return-sign rule](../alignment/README.md)
gives [D,T] = <, since T is a mixed middle by sampling it after
K,L. This forces [D,L] red, as the blue value > would give a blue
cycle on D,L,T. But D,L are independent by the preceding argument
with the ends exchanged.

## What a difference of partner sets forces

Let K be any partner of L and suppose M belongs to N(K) but not
to N(H). Take a separator T of K,M. The mark of H at T must be
red. Indeed H misses K, excluding >, and misses M, excluding <.

The mark of L at T cannot be red since H,L have no common red
target. A conditional low companion D of H in the sign of [H,T]
has [D,T] = <. As before D misses L, so [L,T] cannot be >.
Consequently **[L,T] = < and [L,M] is red**. Writing d for [L,M],
the ordered triangle K,L,M gives

    [K,L] = d,     [K,M] = −d.

Every joint red comparison from K to L has sign d, by taking M
last. Every joint red comparison from K to M has sign −d by
taking L first. In either case a constant rectangle follows by
restricting the red rectangle to exclude the missing sign. A
wrong sign in every restriction would give a coupling with that
sign. In particular all extra partners M of this same K have
the same sign from K.

Moreover **K has no ambiguous partner at all**. If K,B were
ambiguous, then [B,T] = > by inheritance from M. The mark
[L,T] = < now forces L to hit B. This contradicts independence
since K,L are partners.

## Comparable partner sets force independence

Suppose all partners of a high K are partners of a high H.
Then K and H have no joint red contact. Indeed, suppose H to K
is jointly red in sign d. For each partner D of K, take red
rectangles on H,D and K,D and intersect their D sets. In the
joint comparison restrict to the H and K sets of those
rectangles. The K samples thus obtained form a set in K, and
each sends d to every member of the restricted D set by the red
triangle law. Hence every joint red comparison from K to any
partner has sign d. This is impossible since a conditional
companion of K in sign −d is a partner with a joint comparison
in that sign.

## The induced matching

Suppose H,L and K,B are ambiguous and K is a partner of L.
The preceding result gives N(K) contained in N(H), so B is
a partner of H. Applying it with the two pairs interchanged
gives equality. Exchanging ends also gives N(B) = N(L).

The finite table gives classes of probes characterized exactly
by equality of partner sets. To see this, first discard classes
not meeting every extreme test by enlarging the tests finitely.
Every remaining class carries a probe at its end, by the finite
intersection property. Each probe chooses a unique class. The
red cells describe exactly the partner relation, so merging
duplicate rows and columns gives the claimed classes.
By [pairing](paired.md) every class has a neighbour.

After enlarging the extreme tests, **each class is a blue chain**.
Indeed if red edges in a class survived every test, a limit on
such edges would give a joint red comparison between probes with
equal partner sets. This contradicts the preceding argument.
The same reasoning rules out red edges between classes with
comparable partner sets, using the finitely many class pairs.

The equality of partner sets just proved shows that two marked
pairs sharing an endpoint class are the same, and even one cross
hit between marked pairs implies equality. Choose one ambiguous
pair in each marked cell and a separator for each pair. Apply
the [seven-pair exclusion](../parallel/six.md). Its proof and
[checker](../parallel/six.py) apply unchanged. In particular the
two marks of one chosen pair at another separator cannot both be
red because both joint signs are available. The other restrictions
use only the blue cross comparisons, the separating marks and
ordered triangles. This gives the bound six.

## One bounded middle chain per marked rectangle

In one marked pair of classes C,D choose an ambiguous pair H,L
and a separator S of H,L. For each high X in C we have [X,S] = <.
Indeed X misses H, ruling out >. A red mark would force a
conditional low companion of X with mark <, hence hitting L.
But this companion also partners H since N(X) = N(H), contradicting
independence at H,L. Similarly [Y,S] = > at every low Y in D.

Thus beyond a finite extreme test **all ordinary points** in C,D
have their respective marks at S. Otherwise a limit of exceptions
would violate the probe statement. The [common-middle argument](bridge.md)
gives a blue chain in S between two ordinary bounds. Infinitely
many members of that chain lie above any prescribed finite subset
of C and below any prescribed finite subset of D.

## Ordinary signed cells

For any product outside the retained rectangles, each pair of
end probes in it has a constant-label rectangle on sets in the
probes. For a blue product this follows directly from extreme
order. On a red product the sign is unique for that pair of probes
and one can restrict to it as above.

Finitely many such rectangles cover the product after enlarging
the extreme tests. Otherwise take an ultrafilter on pairs passing
the tests and avoiding every finite list of these rectangles.
The marginals are end probes in the given classes. Their own
rectangle must both occur and be avoided. Take the union of the
finite lists for all unmarked products, and subdivide both ends by
membership in the finitely many sides.

In particular if a fixed high probe H has no ambiguous partner,
some set in H consists of points with identical labels to **every**
low point beyond a finite test. Indeed take the constant rectangles
for H against all low probes. Their low sides cover a low region
by a finite subfamily, and one can intersect the high sides in H.
