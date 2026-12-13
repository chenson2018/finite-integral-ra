# A red mark forces separation at a companion

Choose either blue direction as < in a nonempty representation.
A high H and a low L are separated if some nonprincipal W satisfies
[H,W] = < and [L,W] = > in ordered comparisons, sampling the left
probe first. This gives a [red rectangle](README.md) on sets in
those probes.

Assume [H,L] = + and [L,H] = −. Take any mixed return h < w < l
on a joint red comparison between H and L, with middle W. Suppose

    [H,W] = −.

Let N be any negative conditional low companion of H. In other words,
sample x from H, then sample from a low probe receiving sign − from
x. The resulting low marginal is N. We have two conclusions.

1. If H,L are not separated, then [L,W] = > and
   [L,N] = +, [N,L] = −.
2. **N has a separated high partner.** More precisely, suppose H,N
   are not separated. Then [L,N] = +, [N,L] = −. Take any negative
   conditional high companion K of N. On any return K,T,N over the
   conditional contact we have

       [K,T] = <,   [N,T] = >,   [K,L] = >,   [L,K] = <.

   Thus K is a separated high partner of N, in this case with both
   ordered comparisons between K and L blue.

The second conclusion does not require the hypothesis of the first.
Neither conclusion requires a uniform rectangle for H,L. They apply
also after exchanging the ends or reversing the two sign names, with
the corresponding changes to the hypotheses and conclusions.

In particular, if a reciprocal pair H,L has no separator, its two
ordered signs are converse by the [equal sign result](../parallel/README.md).
Orient red so that the signs are +,−. At any return W, the possible
marks at H and L are respectively < or −, and > or +, by the diagonal
and return-sign rules. At least one is red by the hypothesis. They
cannot both be red by the first conclusion. Thus **exactly one mark
is red**. On exchanging the ends and reversing red if necessary, the
two conclusions describe the negative companions on the opposite end
from that red mark.

## When H misses the companion

Suppose H,L are not separated, [H,W] = − as before and [H,N] = >.
This last condition follows, for example, if H,L have a joint negative
comparison in addition to the positive ordered one. Indeed [L,N] = +
by the first conclusion. If [H,N] were red, sampling N after the two
different joint comparisons would require both orientations of a red
triangle with the same other two sides.

Take K,T as in the second conclusion, and a middle V for the
conditional contact of H,N. The following entries are forced.

    [N,H] = <,   [H,V] = +,   [N,V] = −,   [L,V] = <
    [K,H] = −,   [H,K] = <,   [H,T] = +,   [L,T] = <
    [N,T] = >,   [K,T] = <

For **every high probe G** we have the three rules

    [G,H] = <   implies   [L,G] = −
    [G,H] = +   iff       [H,G] is red
    [G,H] = −   iff       [G,T] = <.

Thus one of the three classes given by [G,H] consists precisely of
high probes separated from N by T. These classes form a proper
three-colouring for joint red contacts on the high end. Two probes
in either signed class cannot have a joint red comparison because
sampling H last gives them the same red sign to H. For the remaining
class sample L first, using the first rule.

Consequently **some high region has a proper three-colouring** of
its ordinary red graph. Colour x by its sign or blue direction to H,
which has just the three possible values above. If every finite high
test left a red edge within a colour, extend the filter of such pairs
passing the tests to an ultrafilter. The marginals would be high
probes in one class with a joint red contact. The
[ordered triangle](../ordered_triangle.md) shows that all three
colours occur in every high region.

## Finite verification

Run `python3 -B transfer.py` here with Python 3 and the standard
library. The [checker](transfer.py) regenerates the clauses, then
verifies the [certificate](transfer.json.gz) by
[unit propagation](../matching/octahedron.py). Its output gives the
total clause count, the number selected and the number of extra
deductions verified.

    marks 5044 177 79
    transfer 67487 1051 460
    cover 83558 638 350
    hits 83558 530 224
    separate 83558 445 193
    table 83557 329 177

In the first two tests H,L,W are 0,1,2. Take the companion N at 3 and a
positive high companion of L at 5. Each companion is followed by its
own return middle. In the second test take both high companions of N
at 7 and 9, so K,T are 9,10. Add both low companions of K at 11 and
13. Use the [sampling and witness rules](../alignment/crossing.md).
The first return uses its two blue sides and both ordered comparisons
of H,L. Its particular joint red sign need not be specified. The
second test also applies the overlap rule to probe rows.

Each tuple (i,w,r,s) in `extra` uses a joint blue side between an
endpoint i and its return middle w. Sample that side with its generic
labels to all the probes, then take an ordinary witness z with red
signs r,s from the two samples to z. Both triangles with z and any
probe sampled later must be legal. The extra rows are used only as
first samples in comparisons to probes, with no requirements on
comparisons between different witnesses.

Finally exclude separating marks on all probe columns for H,L in
the first test and for H,N in the second. Deny the conjunction of
the three or six displayed entries respectively. Each test yields a
contradiction.

The last four tests use H,L,W,N,V at 0 through 4, a positive
companion of L and its middle at 5,6, and K,T at 7,8. Place G at 9.
Add a negative low companion of K and both low companions of G,
each with a return middle. Use the overlap rule on probe rows.
Require [H,N] = > and forbid every separating column for H,L.
The tests deny the three rules for G and the displayed table in turn.
