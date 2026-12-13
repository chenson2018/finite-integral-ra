# Ordered triangles with a cyclic comparison back to the first probe

Take high probes X,Y,Z with

    [X,Y] = [Y,Z] = [Z,X] = d,   [X,Z] = −d

for a red sign d. The brackets denote ordered sampling. Say P hits Q
when [P,Q] is red. Assume X and Z have no common high hitter. If one
exists it gives two sampling orders for a red triangle, since X,Z
are reciprocal.

**Detection of the high end.** A nonprincipal ultrafilter W is high
if and only if none of [X,W], [Y,W], [Z,W] is >. Consequently
**X,Y,Z hit every high probe between them**.

To prove this, only the converse needs checking. Suppose W is not
high. Then W has an ordinary upper bound, since there is some finite
test it fails and W is nonprincipal. Call [P,W] the mark of P.
By [MiddleColour](../../MiddleColour.lean) some high probe has
mark >. Any such probe hits every high probe marked <, by the
ordered triangle test. Also, when a mark is red, every high target
of that sign is marked >. This is `aboveMiddle`, applied at a
generic ordinary sample. It holds for a conditional high companion
as well, since sampling W last tests the fixed mark of the target
chosen at each ordinary point.

Suppose none of X,Y,Z is marked >.

* X has mark < since the two red signs would force Y or Z to
  have mark >.
* Z cannot have mark < because X and Z would have a common high
  hitter. Mark d would force X to have mark >. Thus Z has mark −d.
* Y cannot have mark d because Z is not marked >. Nor can Y have
  mark −d, by cyclicity on Y,Z,W. Hence Y has mark <.
* Take a conditional high companion T of Z of sign −d. Then T has
  mark >, so it hits X and Y. Cyclicity on T,X,Y gives [T,X] = d.
  But [Z,X] = d too, impossible by sampling X after the joint
  red pair Z,T.

Thus one of X,Y,Z must have mark >, proving detection. For any high
probe H take a mixed return h < w < l with high and low endpoint
marginals H,L, as in the [return rules](README.md). The middle
marginal W is nonprincipal and has an ordinary upper bound. A probe
of mark > hits H by the joint blue pair h < w. This proves the
coverage claim.

## Blue successors

Suppose in addition that [Y,X] and [Z,Y] are blue. Each extra
hypothesis follows from absence of a second ordering on the original
triangle. Consider a coupled pair h < w with high marginal H and
a marginal W that is not high. W cannot be principal because h is
high. Again any high probe of mark > must hit H.

* If H = X, the only possible mark > among X,Y,Z is at Z. Thus
  Z has that mark. Also Y cannot have mark < since then Z would
  hit it. So Y has a red mark.
* If H = Y, the only possible mark > is at X, so X has this mark.

Consequently every common blue successor of X,Y has high marginal.
So does every intermediate in x < w < y, y < w < x or x < w < z,
where lower-case letters have the indicated high marginals. Indeed
the mark > just forced by the first step would force a hit at the
last marginal by the second step. In these three cases that would
mean respectively Z hits Y, X hits X or Z hits Z, all impossible.
This reasoning requires only the individual pair couplings with
the same marginal W. It includes any simultaneous choice of all
three samples.

In ordinary terms, given any finite high test there are sets in
X,Y,Z such that all the indicated successors and intermediates
for points in those sets pass the test. Otherwise the failing
triples for one of the finitely many patterns have a limit as
the sets shrink, contradicting the high marginal just proved.
