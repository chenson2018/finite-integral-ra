# An unseparated pair forces a hit on every negative companion

Suppose H is high, L is low and the two probes are reciprocal
but have no separator. Name the ends and signs as in the
[transfer theorem](../rectangle/transfer.md), using a mixed return
with middle W such that

    [H,L] = +,   [L,H] = −,   [H,W] = −,   [L,W] = >.

**For every negative conditional low companion N of H we have
[H,N] = −.** This allows separated pairs of either sign pattern
elsewhere.

By transfer, [L,N] = +. Sampling H,L,N in that order rules out
[H,N] = +. Suppose [H,N] = >. Fix the choices of low targets
U(x) in sign − at ordinary x whose marginal at H is N.
Take a negative conditional high companion J of N. Use middles
V and T on the conditional returns H,V,N and J,T,N respectively.
The [table when H misses N](../rectangle/transfer.md#when-h-misses-the-companion)
gives

    [H,V] = [H,T] = +,   [N,V] = −,   [J,T] = <,   [N,T] = >,
    [H,J] = <,           [J,H] = −.

Since [N,V] = −, the [conditional return-sign rule](../alignment/README.md)
gives [J,V] = >. Sampling H before T,V shows [T,V] is blue
because H sends the same sign to both. Sampling V after the
joint J < T rules out [T,V] = <. Thus [T,V] = >.

Take an ordinary x from H and put U = U(x). We may require

    [x,V] = [x,T] = +,   [x,J] = <,   [x,U] = −,   [U,T] = >.

In the last comparison T is fixed before choosing x. The test
that an ordinary sample sends > to T belongs to N, so for generic
x it belongs to U(x), by the definition of the conditional marginal.

Take an ordinary y from J with x < y, [y,H] = − and [y,T] = <.
Choose an ordinary z with x → z → y by saturation. Here an arrow
denotes sign +.

* Since x sends + to z,V,T, both [z,V] and [z,T] are blue.
  Since y sends − to z,H, we have [z,H] blue, hence <.
* Sampling z before the joint H < V forces [z,V] = <.
  Now [T,V] = > rules out [z,T] = >. Thus [z,T] = <.
* Both y and z hit U. Indeed each has mark < at T whereas
  [U,T] = >, so the blue direction > to the low probe U
  is impossible by taking T last.

The edge x → z and [x,U] = − now force [z,U] = +. Sampling U
after z → y is impossible since y hits U too. This proves the
claim.
