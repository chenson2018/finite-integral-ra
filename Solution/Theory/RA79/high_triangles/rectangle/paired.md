# Every end probe has a reciprocal partner

In every nonempty representation each high probe H has a low probe
L with both [H,L] and [L,H] red. This holds with the ends exchanged.
By [separation](../parallel/separated.md) one can also choose a
nonprincipal column T with [H,T] = < and [L,T] = >. Thus each end
probe lies on one side of a [red rectangle](bridge.md).

## Reduction

Suppose a high H has no reciprocal partner. By the
[single sign theorem](unpaired_sign.md) we may name the signs so
that H sends a positive crossing to a low L and misses every
negative conditional low companion N. We have

    [H,L] = +,   [L,H] = <,   [H,N] = >.

By the [path exclusion](unpaired_path.md), L has a high partner P.
The [partner theorem](partner_sign.md) yields

    [P,L] = −,   [P,H] = +,   [H,P] = <.

Take a separator T of P,L. Sampling P then L then T gives a joint
return P,T,L. We do not need the sign of [L,P].

## Choosing the columns

Use eleven initial columns in this order, numbered from zero.

    H  L  P  W  T  N  V  J  D  K  E

Take L as the constant positive low target of a generic H sample.
Take N as a negative conditional low companion of H. At N take
conditional high companions J,K in signs +,− respectively.
Use mixed returns on these four choices with middle columns
W,V,D,E respectively. For each choice form the middle marginal by
sampling the parent, then sampling its actual target probe and
taking a return between the ordinary points. With the parent
point fixed the middle itself has a probe as its distribution.

Take an ordinary x from H with its generic labels to these columns.
Keep three further columns at indices 11 through 13.

* B is the middle at x against L, so x < B and B < L jointly.
* U is the actual negative low target at x for N. Its middle C
  satisfies x < C and C < U jointly.

Require B,U,C to agree with W,N,V respectively in their labels to
the first eleven columns. This uses the [late sampling rule](hit.md).
In particular the two middles come from choices made at the same
ordinary point x.

Now take an ordinary y from **N**, with its generic labels to all
fourteen columns already fixed. At indices 14,15 keep the actual
negative high target Q at y for K and its middle G. Thus Q < G
jointly and G < y. Require Q,G to have the labels of K,E
respectively to all fourteen columns. These conditions are possible
by the same rule applied after x,B,U,C are fixed. There is no
requirement that y be drawn from U. No comparison between x and y
is used.

## Checking the contradiction

Apply the [sampling tests](../parallel/turns.md) without overlap.
Every retained middle B,C,G is nonprincipal and fails both end
tests as in the [fixed parent argument](hit.md). For example
B is jointly below a low sample so it cannot be fixed or high,
and x < B excludes the low end. Thus at each retained middle M
the return-sign rule applies to the four initial conditional
choices. If a parent has mark d at M then its companion in
sign d has mark > for a high companion and < for a low one.
Indeed at a generic ordinary parent sample the rule holds for
the actual target, and this mark passes to its marginal. The
column M is fixed when applying this argument, even if chosen
using x or y.

Each tuple (i,w,a,b) in the checker uses an ordinary witness
receiving signs a,b from samples of i,w joined by a blue side.
Choose the samples with their generic rows to all sixteen columns,
independently for each witness. Index −1 denotes the already
fixed x and −2 denotes the fixed y. In these cases sample the
middle alone with its generic row and its prescribed comparison
to that point. Such samples exist by finite intersection.
Check each witness against every column sampled last.

Run `python3 -B paired.py` here with the standard library and
assertions enabled. The [checker](paired.py) rebuilds the clauses
and verifies the [certificate](paired.json) by
[unit propagation](../matching/octahedron.py). The counts are
the generated clauses, retained clauses and intermediate deductions.

    70286 834 309
