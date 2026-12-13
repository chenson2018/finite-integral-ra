# Bipartite ordered comparisons force a full side

Fix either blue direction. Suppose the high probes split into two sides
L and R with no ordered red comparison inside either side. A probe
**hits** another when the ordered comparison is red. Call a probe
**full** if it hits the entire opposite side, **partial** if it hits
some but not all of it, and a **sink** if it hits nothing. We show that
one whole side consists of full probes.

Use the [three hitters](../../three_hits/README.md) covering all high
probes. Both sides occur among them, since they cover themselves too.
One side, say R, contains only one of the three, counting repetitions.
This probe A is full. We do not assume that the partition is given
by an ordinary test.

## Two return rules

Write −d for the other red sign. A conditional companion of sign d at X
is obtained by choosing a high target of sign d at each ordinary sample
of X, then sampling this target. We can also choose low companions. The
joint label from X to its companion is d. An ordered label from the
companion to any fixed probe is the generic value of that label on the
chosen targets. The same holds for labels **from a fixed ordinary
point** to these targets. This last rule would generally fail with a
probe in place of the ordinary point.

Use the [mixed middle rules](README.md#mixed-middles). For a return
from high Z to low K, mark 4 forces a hit on Z and requires the opposite
side to Z. Mark 3 requires the side of Z. A red mark d forces mark 4 on
all high targets of that sign, including conditional companions.

We also use a return from Z to an ordinary point p hitting Z. Take a
middle W with z < w < p and put m(X) = [X,W]. It is nonprincipal since
z cannot be below any fixed point generically. Mark 4 still forces a
hit on Z. A high X missed by p cannot have mark 3, since p < x and
x < w < p are incompatible. A red mark d still sends high targets of
that sign to mark 4, since only an upper bound on W is needed for
[aboveMiddle](../../MiddleColour.lean). This also applies to conditional
companions. Thus if p misses X and X misses Z, the mark at X is red.

## Missing a probe

Let X miss an opposite probe Z. Use a mixed return from Z to any
conditional low companion. The mark at X must be a red sign d. Every
conditional high companion X' of sign d hits Z and is therefore on
the side of X. No ordered hit from X can have sign d, since its target
would also have to hit Z. Consequently every partial row has just
one sign, −d. For such a row d is independent of Z, and **each** of
its conditional high companions of sign d hits every opposite probe
missed by X. Here and below one can fix the companion before testing
any of the missed probes.

If a full probe F lies opposite X, sample F before the joint pair
X,X'. Cyclicity forces [F,X] = d and [F,X'] = −d. This determines d
even at a sink. In particular for every X in L define a(X) = [A,X].
If X is nonfull in L its companions of sign a(X) have the coverage
property just proved and have the opposite value of a.

## When each side contains a full probe

Suppose both sides also have a nonfull probe. Each side contains a
joint red pair by the previous argument. Thus every full probe hits
two fixed opposite targets with opposite signs by sampling before
such a pair.

The two sides are open and closed in the space of high ultrafilters.
Indeed a probe with an outgoing hit has a neighbourhood on its own
side by testing that hit. For any nonfull X with sign d as above,
take a mixed return from X to a conditional low companion of sign −d.
Then m(X) = 3. Mark 4 would force a diagonal hit. Mark d would give
mark 4 to X' on the side of X. Mark −d would give mark 3 at the low
endpoint, forcing a diagonal low hit. Thus the test m = 3 gives a
neighbourhood on the side of X even at a sink. All tests here read
an ordered label towards a fixed probe. Both sides are therefore compact.

A full probe F generically consists of ordinary points hitting the
entire opposite side. To see this, fix its two opposite targets with
opposite signs. Ordinary p with these two labels collectively hit
every opposite probe by fullness. Take a finite subcover, using the
clopen tests given by hits from ordinary p. For generic x of F each
of these p is below x, since they share a signed target with x and
x passes the finite test. If x misses any opposite Z, some p hits Z.
By [tailAbove](../../TailForcing.lean), all high targets of one sign at
x hit Z. One fixed target of x of that sign lies on the side of Z,
a contradiction.

Consequently there is no joint blue comparison between opposite full
probes. Two ordinary points each hitting the whole side opposite it
cannot be blue to one another. A common red successor would have a
high target in the direction back to both points, missed by both.

Take opposite full probes, sample them in order and choose a common
blue successor. Its marginal T is high by the
[finite test argument](README.md#the-three-high-types), which uses
only that no high probe hits both endpoints. If T is full this gives
the forbidden joint blue comparison. Otherwise use the mixed return
just constructed at X = T. A full probe opposite T has mark 4, since
mark 3 requires the side of T and either red mark sends a target on
the side of T to mark 4. Sampling W after the joint blue edge from
that full probe to T now gives a blue cycle. This proves the claim
when both sides have a full probe.

## When L has no full probe

No P in L is a sink, since its high companion P' of sign a(P)
would be full. Thus P and P' are partial, with respective row signs
−a(P), a(P), and together hit all of R.

Suppose Q in R is nonfull. At any missed opposite probe choose a
mixed return as in the missing-probe argument, giving a sign d at Q
and a conditional companion Q' in R of sign d. Every P in L hits
exactly one of Q,Q'. It cannot hit both by its single row sign and
cyclicity. If it missed both, P' would hit both.

Suppose P hits Q. Then P' hits Q' and misses Q. Choose ordinary p
from P' hitting Q' and missing P,Q. Take an ordinary return from Q'
to p. The marks at P and Q are red. The mark at P is a(P), since
the other sign would force Q to hit Q'. By cyclicity on P,Q,W the
mark at Q is −a(P). This cannot be d, since it would send Q' to
mark 4 and force Q' to hit itself. Thus a(P) = d.

Some P hits Q by incoming coverage. This determines d independently
of the chosen miss, even for a sink Q. So Q' hits all the misses of Q.
Also P hits Q exactly when a(P) = d, since if P misses Q then P'
hits Q and a(P') = −a(P).

If Q' is nonfull then Q and Q' are both partial. Fix any P hit by Q.
Among P,P' each of Q,Q' hits exactly one, and Q' hits P'. Choose an
ordinary point from Q' hitting P' and missing Q,P. Return from P' to
this point. The marks at Q,P are red. The mark at Q is d, since the
row sign −d would force P to hit P'. Thus P has mark −d, ruling out
a(P) = −d by the diagonal at its companion P'. Hence P hits Q by −d.
The mark at P forces Q to hit P', a contradiction.

It remains that Q' is full. Every full R probe sees each P in L by
a(P), by sampling before P,P'. Use again the ordinary return from Q'
to p in the paragraph giving a(P) = d. At generic q of Q let T(q)
be the high target of sign d giving Q', and U(q) a high target of
sign −d. As Q has mark −d, U(q) hits Q'. Thus U(q) belongs to L
and has a(U(q)) = −d. Generically T(q) hits the two fixed probes P,P'
by opposite signs, as Q' does. Hence T(q) belongs to R and is full.
Now [T(q),U(q)] = −d. Sampling the two targets in this order after
q requires that label to be d, a contradiction.

This proves that all of R is full in the remaining case. The
[one full side calculation](README.md) finishes the exclusion.
