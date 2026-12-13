# An ordered hit forces separation or a colouring at an end

Call a high probe H active if it hits some low probe in ordered
samples, with H drawn first. If H is active, one of the following
holds.

* Some low probe is [separated](bridge.md) from H by a return middle.
* Some high region has a proper three-colouring of its red graph.
* Some low region has a proper four-colouring of its red graph.

The statement also holds with the two ends interchanged. Thus if
the high end needs at least four colours and the low end needs five,
the [fifteen-partner theorem](../alignment/fifteen.md)
gives a list of at most fifteen low probes such that every active
high probe forms a red rectangle with some probe on the list.

## Two returns

Write + and − for the two red signs. Reverse them if necessary so
[H,N] = − for some low N. Take a return h < v < n on that ordered
comparison, with middle V. Also take a positive conditional low
companion L at H. Thus after drawing h from H, sample from a low
probe receiving + from h. Take a return h < w < l on this contact,
with middle W. We claim

    [H,V] = < or +,    [H,W] = < or −.

Indeed mark > at either middle would make H hit itself. Mark −
at V would give N mark < by the return-sign rule, forcing N to
hit itself. Mark + at W is impossible in the same way by the
conditional version of that rule.

If either mark is <, then either that column separates H from
some low probe, or **no low probe has mark > there**.

If both marks are red, the finite tests below prove three restrictions
on high probes, with marks taken at W.

1. No two high probes with red marks are jointly red, even with
   opposite marks.
2. No two high probes marked < are jointly red.
3. If a pair of high probes marked > is jointly red, then no two
   high probes missing H are jointly red.

There is no assumption about the reverse comparison [N,H].

## Obtaining the colourings

At any return column, the two red marks individually give independent
classes for joint red contacts, by sampling that column last.
Every probe marked < hits the low endpoint of that return by sampling
the probe before the coupled middle and low endpoint. Consequently when
mark > is absent at the low end, the two red signs and the two signs
to the low endpoint for mark < suffice.

When both marks of H are red, we can instead use three colours for
high probes.

* If no two high probes marked > at W are jointly red, use the
  classes at W given by red, < and >.
* Otherwise use [G,H] as the colour of a high probe G. The two
  signed classes are independent by sampling H last. The third
  class consists of the high probes missing H, and is independent
  by the third restriction.

In each case the colouring uses comparisons to fixed columns drawn
last. The same rule therefore gives a proper colouring on some
ordinary region at the indicated end. Otherwise take a monochromatic
red edge passing each finite test and extend the filter of such
pairs to an ultrafilter. The marginals are probes at that end with
the same colour and a joint red contact, a contradiction.

## Finite tests for two red marks

Suppose [H,W] = − and [H,V] = +. For each test take H,L,W,N,V
at 0 through 4 and assume a joint positive edge between high probes
A,B at 5,6. The calculations deny the three restrictions in order.

* In `red` impose [A,W] = − and [B,W] = +. These are the only
  possible red marks by sampling W after the joint pair. Add three
  conditional companions, positive at L, negative at N and negative
  at A, always on the opposite end from the parent.
* In `below` impose that A and B are marked <. Add just the positive
  high companion at L.
* In `above` impose that A and B are marked >. Take C,D at 7,8
  high with [C,H] = [D,H] = < and a joint positive edge from C to D.
  Add a negative high companion at N and both low companions of C
  and of D.

Each additional companion is followed by its own return middle.
Use the [sampling rules](../alignment/crossing.md) and the overlap
rule on probe rows. A tuple (i,w,r,s) in `extra` specifies a coupled
blue side i,w of a return. Choose ordinary samples of that side with
their generic labels to all probes and take an ordinary witness
receiving signs r,s from those samples. Its row may be used as a
first sample, as in the [companion calculation](transfer.md).

Run `python3 -B active.py` with standard Python. The
[checker](active.py) rebuilds the clauses, selects a subset and
checks further deductions from the [certificate](active.json.gz)
by [unit propagation](../matching/octahedron.py), ending in conflict.
The counts are generated, retained and additional clauses.

    red 40535 669 260
    below 10805 124 77
    above 106067 1163 395

## If the ordered hit has a red mark at its source

We obtain a stronger conclusion for this case.

**Theorem.** Let H be high with a low ordered target L. If some
mixed return on H,L gives H a red mark, then either H is separated
from a low probe or some high region is properly three-colourable.

Here reverse the sign convention in the preceding proof. Take
[H,L] = +, so the red mark [H,W] at the given return is −.
Take a negative conditional low companion N at H and a return
middle V on this contact. If [H,V] is red, the two-red-mark result
above applies after exchanging the signs, L with N, and W with V.
That result uses just the two joint blue sides of the return on the
ordered hit, so applies regardless of the coupling chosen for W.

It remains that [H,V] = <. Take a negative conditional high
companion K at N, with return middle T. Suppose H has no separated
partner. The test `source` shows that one of these two classes of
high probes G contains no joint red pair.

* [G,H] = <.
* Neither [G,H] nor [G,K] is −.

In the first case use [G,H] as the colour. In the second case colour
by [G,H] = −, then [G,K] = − if the first test failed, then the
remaining class. Each class chosen by a fixed sign to a column is
independent by sampling that column last. These rules again give
three colours in an ordinary high region.

In particular, if each end requires at least four colours, every
reciprocal pair has at least one endpoint in a separated pair.
Indeed take a return on the reciprocal pair. Two blue marks already
separate it, and a red mark gives the theorem at its own end.

### Verification of the stronger conclusion

Number H,L,W,N,V,K,T from 0 through 6. Use a joint positive pair
of high probes 7,8 in the first class above, and another such pair
9,10 in the second. Add both high companions at L and the positive
high companion at N. At 7 and 8 add positive low companions. At 9
and 10 add both low companions. As before each extra companion has
its own return middle. The ordered hit L serves also as a positive
companion at H. In particular its mark implication follows already
from the ordered hit. The rules are as in the three previous tests.
Forbid every probe column separating H from any low probe of this
configuration. The further output from the same checker is

    source 391842 2985 1942
