# One sign forces mixed hits

Assume that no high region and no low region has a proper four-colouring
of its red edges. Fix either direction of blue as <. An ordered
comparison [X,Y] samples X first. Its red values are + and −.

**For every high probe H there is a sign s such that H hits every
conditional low companion L of sign s.** In fact every mixed return
H,W,L on that contact satisfies [H,W] = <. In particular H is never
silent, and every such W separates H from some low probe. The partner
separated from H need not be L. Reversing blue gives the dual result.

Thus the [fifteen-partner bound](../alignment/fifteen.md) gives a fixed
list of at most fifteen low probes such that every high probe forms a
red rectangle with some member of the list. There is a dual list of
high probes. The sign conclusion here does not specify the sign of
the ordered hit.

## Two returns at H

A conditional low companion L of H at sign s is obtained by sampling
an ordinary h from H and then a low probe receiving sign s from h.
Use the [sampling and return rules](../alignment/crossing.md). In
fact the proof works for every L satisfying these two properties.

* There is a joint comparison of sign s from H to L.
* For every mixed return middle U, [H,U] = s implies [L,U] = <.

Choose a return h < w < l on the joint comparison. Its middle
marginal W has [H,W] either < or the sign opposite to s. Indeed >
would force [H,H] red, and the mark s would give [L,W] = < and
force [L,L] red. A mark < at H forces [H,L] red by sampling H
before the coupled blue side W,L.

We exclude the following configuration.

* H has a joint positive comparison with a low probe L, with
  return H,W,L and [H,W] = −.
* H has a negative conditional low companion N, with return H,V,N
  and [H,V] = +.

Only the second contact needs the conditional rule. This exclusion
suffices because if neither sign works we can take the two offending
returns. In particular it also applies when the first mark arises at
a return on a joint positive contact with no conditional hypothesis.

## The four red pairs

Take any mixed return with high endpoint P, low endpoint Q and middle
U. Write mark for the ordered entry to U.

* Each probe marked > hits P and each marked < hits Q. Thus on either
  end each blue mark class has a proper two-colouring for joint red
  contacts by its sign to the corresponding endpoint, sampled last.
* On the high end every probe marked > hits every probe marked <,
  by the blue triangle test. If there is a joint red pair in the
  class marked <, all probes marked > have the same sign to the
  first member of that pair by cyclicity. Hence the class marked >
  is independent. On the low end exchange < and >.

Consequently on either end the two blue mark classes together take
at most three colours. The red marks must contain a joint red pair
on that end. Otherwise one more colour suffices. All these rules
use labels to fixed probes sampled last, so a proper colouring of
the probes gives one on a sufficiently far ordinary region. Indeed
a monochromatic red edge passing each prescribed finite test would
give a joint red pair of that colour by taking ultrafilter limits.
Also each blue mark must occur at each end, since one blue mark
alone takes at most two colours and the red marks take at most two
by splitting their signs. In particular a low probe marked > at W
exists, as required for separation when [H,W] = <.

Apply the red pair requirement at W and V on both ends. Orient each
pair A,B with a joint positive comparison from A to B. Their marks
at that middle must be −,+ respectively by sampling the middle last.
The four joint samples are separate.

## Verification

Run `python3 -B silent.py` with python-sat, or add `--stdlib` for
a standard Python replay. Keep assertions enabled. The counts of
generated clauses, retained clauses and deductions are

    1011136 12202 9694

The [checker](silent.py) uses H,L,W,N,V at indices 0 through 4.
The four joint pairs start at 5,7,9,11. The first two are high, the
last two low, and within each end the first uses W and the second V.

In `opts` take parents in the order 1,3,5,6,7,8,9,10,11,12.
Option 2i takes a positive conditional companion of parent number i
on the opposite end, and 2i+1 a negative one, starting at i = 0.
Append the companion and then its middle in the listed order.
The two original returns followed by these thirteen returns give
fifteen triples. Use the overlap rule on probe rows.

For an entry 8k+4a+2b+c in `witnesses`, take return number k starting
at zero. Use its high endpoint for a = 0 and low endpoint for a = 1.
Sample the coupled blue side between that endpoint and the middle,
with generic comparisons to all fixed columns. Take an ordinary
witness receiving red signs from the endpoint and middle selected
by b and c respectively, zero for positive and one for negative.
Only triangles through each endpoint and a column sampled later
are needed in addition to the general first-sample rules.

The [compressed data](silent.json.gz) supply untrusted clause indices
and intermediate deductions. The verifier checks each deduction by
unit propagation under its negation, followed by a final conflict.
