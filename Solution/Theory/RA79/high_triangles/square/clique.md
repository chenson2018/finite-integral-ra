# At most five probes in a joint red clique at one end

Fix a choice of blue direction < and a clique C of high probes with
pairwise joint red contacts. These contacts need not be simultaneous.
We use [X,Y] for the comparison sampled first from X and then from Y.
Say X hits Y if [X,Y] is red. For ordinary x the notation [x,Y] uses
only the sampling of Y.

**Theorem.** C has at most five members. If C has five members then
every ordinary point hits one or two of them. Every probe at either end
hits one or two of them and receives hits from one or two of them.
A member of C hits every low probe jointly red to it.

## Counting the marks

For any probe Q let I(Q) be the members of C hitting Q. Each sign
occurs at most once among those hits. Indeed, sample Q after the
joint pair and use cyclicity of red triangles. Likewise any probe or
ordinary point hits at most two members of C, at most one per sign.

Two different members u,v of C cannot have two common targets Y,Z
that are jointly red. For a joint arrow Y to Z, sampling u before
this pair forces [u,Y] to be the forward red arrow and [u,Z] its
reverse. The same holds for v, contradicting the sign bound at Y.

Take any high H and any jointly red low L. Choose a joint return
h < w < l and write W for its middle probe. As in the
[return rules](../alignment/README.md), consider the marks [i,W]
for i in C. Put

    U = {i in C with W < i in this comparison}
    V = {i in C with i < W in this comparison}.

Then U is contained in I(H), since otherwise sampling i before the
joint side h < w gives i < h < w < i. Similarly V is contained in
I(L). Every u in U hits every v in V, since the only possible blue
comparison into the high column v would give u < v < W < u.
Consequently U,V each have at most two members and cannot both have
two. At most two members of C have red marks. This proves the bound.

The same argument works with **any fixed ordinary endpoint p** such
that [p,H] is red, using h < w < p. The middle marginal is still
nonprincipal because h cannot be below any fixed ordinary point
generically. In this case V is contained in the set of members of C
hit by p, since i < W and p < i would give p < i < W < p.

## Equality

Assume C has size five. In every such return U and V have sizes
one and two in some order, with both red marks present. For H in C
we have H in V. Indeed all of U hit every member of V as well as H.
If H were outside V this would give either three targets in C or
two common targets in C for the two members of U.

It follows that H hits every jointly red low partner. Every probe
at either end has a joint red partner at the other end by choosing
opposite-end signed neighbours conditionally. Hence I(Q) is nonempty
for every end probe Q. Every ordinary p has a high red target, so
the ordinary-endpoint version shows that p hits at least one member
of C. The same statement holds for any probe by the finite partition
into the possible ordinary rows on C.

Here are two refinements.

* Suppose p hits only i in C. For any high H hit by p we have
  V = {i}, so U has size two and equals both I(H) and I(i). Even
  the two signs agree at the two columns, by sampling those columns
  after a joint contact between the members of U. The common-target
  observation shows that no two high targets of p are jointly red.
  In particular if Y and Z are jointly red high probes and X hits
  both, then X must hit two members of C. Apply the assertion to an
  ordinary sample from X with the specified finitely many comparisons.
* Suppose H is any high probe with I(H) = {u}. For every ordinary
  p hitting H, we have U = {u}. Thus V is exactly the set of two
  members of C hit by p and is also exactly the set hit by u. Their
  joint contact pins both signs in the row of p. In particular the
  ordinary support of H is independent on red edges, since all its
  points see a fixed member of C by the same red sign.

Reversing blue gives the corresponding statements for a low clique.

## A high probe with only one incoming clique member

Suppose I(H) = {u}, where H is any high probe. Write i and j for the
two targets of u in C. For every joint low partner L of H, the return
above has U = {u} and V = {i,j}. Thus i and j both hit L.

Conversely **L hits both i and j**. Its nonempty set of targets in C
is a subset of {i,j}, since a hit from L implies a joint contact and
each clique member hits all its joint low partners. Suppose L hits
only j. It cannot hit H, since a generic l from L would then hit H
while having j as its only target in C. The singleton refinement gives
two members in I(H), contrary to assumption.

In this situation [L,W] has to be red. A forward blue mark would
force a hit at L itself and a reverse blue mark would force a hit at
H. Choose a generic ordinary l from L with this red mark r and sole
target j in C. Take a high probe K with [l,K] = r. By the
[return-sign rule](../alignment/README.md), W < K in the ordered
comparison from K. Thus K hits every member of V, in particular j,
using the same blue triangle argument as for members of U. But K and
j are high targets of l and so cannot be jointly red. This contradiction
proves the converse.

Consequently the low joint neighbours of H have no joint contacts
with one another, by the [square exclusion](README.md) using i and j.
Every ordinary point hitting H has the same two targets in C with the same
two signs as u. For every such low L these signs also give [L,i] and
[L,j]. If H = i, then i and j miss each other in both sampling orders.
We already know j misses i since only u hits i. A chosen joint sign between i and j
pins [i,L] to the same red sign for every such L, by sampling L last.
Choose a joint low partner L with the opposite sign of contact from i,
available by the extreme neighbour property. The pair i,L then admits
both joint signs and cannot have a common target. Since L hits j, i
must miss j too.
