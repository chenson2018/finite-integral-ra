# Both endpoints acquire separated partners

Consider the oriented reciprocal pair H,L without any red rectangle
from the [late comparison argument](late.md). Use the same notation.
Thus W is the middle of a return H to L, and N,V and P,T are the
negative conditional low companion at H and positive conditional high
companion at L, each with its own return middle.

**V separates H,N and T separates P,L.** In particular there are
sets in H,N forming a rectangle of constant negative red sign. Indeed
[H,L] = + and [N,L] = − by [transfer](transfer.md), so sampling L
last forces that sign on every joint red comparison from H to N.
A positive comparison on every choice of sets would give a joint
positive comparison. Exclude those comparisons and restrict to the
[red rectangle](bridge.md) given by V.

## Verification

By [the path lemma](../../UniformRed.lean) there is a nonprincipal
Z with joint positive comparisons H to Z and Z to L. Z cannot be
high by [orientation](directed.md). The first test excludes low Z.
This applies to every such path, even if the two joint comparisons
are not simultaneous.

Consequently Z has ordinary upper and lower bounds. Indeed failure
of the high test on a finite set implies some point in the set is
above Z in ordered comparison, and dually for the low test. The
[bounded column rule](../../MiddleColour.lean) applies to Z. At
any row, an ordered red mark to Z forces every ordered high target
of its sign above Z, and every low one below Z. Furthermore there
is some high K with [K,Z] = > by `someAboveMiddle` in the same file.
The second test now forces [N,V] = > and [P,T] = <. Together with
[H,V] = < from the late comparison and [L,T] = > by orientation,
these are the required marks.

For both tests, place H,L,W,N,V,P,T,Z at indices 0 through 7.
Use the [sampling rules](../alignment/crossing.md) with conditional
choices N,P. The initial ordered entries follow from the orientation,
transfer and late comparison results. No column can separate H,L.

* In `bound`, suppose Z is low and take a mixed return on H,Z.
* In `separate`, place K at index 8. Add both high conditional
  companions of N and positive low conditional companions of
  P and K, each with its own mixed return. On the joint blue sides
  H,W and N,V take ordinary samples with the generic rows to every
  column. Take a witness receiving −,+ from H,W and separately one
  receiving +,− from N,V. Deny the two asserted marks together.

Run `python3 -B split.py` here with the standard library. The
[checker](split.py) regenerates the clauses, restricts to a subset
and checks the deductions in the [certificate](split.json.gz) by
[unit propagation](../matching/octahedron.py). The counts of generated,
retained and additional clauses are

    bound 7203 71 52
    separate 50759 626 345

Both deductions end in conflict.

## The other failure of a constant sign

Now assume only that H,L are reciprocal and have **no separator**.
If there is no constant red rectangle for H,L we can orient as
before by the [orientation theorem](directed.md). In this orientation
the ordered signs are +,−. In fact **there cannot be a joint
negative comparison from H to L**.

Suppose there is such a comparison. For the negative conditional
low companion N of H, the [transfer theorem](transfer.md) gives
[L,N] = +. Thus [H,N] is blue, since the two joint red signs on
H,L cannot both complete a red triangle on sampling N last. The
missed companion case of that theorem now gives a return column D
with [L,D] = < and [N,D] = >.

Take ordinary x,y in the joint negative comparison of H,L.
Require y < D and, for the actual negative low target U chosen
at x in forming N, require [U,D] = >. The latter requirement
holds for generic x since N is the marginal of U over x. We have
x to y negative and x to U negative, so y misses U. As U is low
this means y > U. The ordered triangle y,U,D is then a blue
cycle, since y < D. This is impossible.

Thus if H,L had even an unsigned red rectangle, we could shrink
it to a constant positive one by excluding negative pairs, contrary
to assumption. The case remaining is exactly that of the two
tests above. Consequently **if any reciprocal pair lacks a
separator, some high and low probes have a rectangle of constant
red sign**. No hypothesis about proper colourings is needed.
