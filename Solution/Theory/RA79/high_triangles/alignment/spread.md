# Three silent probes determine the entire high end

Fix either blue direction. Call a high probe **silent** if it has no
ordered red comparison to any low probe when sampled first. The
[one-direction argument](README.md) shows that among silent probes,
noncontact is an equivalence relation. A contact means that some joint
sample is red. Contacts between silent probes are red in both orders.
See also the Lean results in [SilentPairs](../../SilentPairs.lean)
and [SilentTwins](../../SilentTwins.lean).

We obtain the following alternative in any nonempty representation.

* There is a finite test after which the high points admit three
  colours numbered modulo three, and every red arrow goes from i to
  i+1. At the level of probes, three fixed silent probes detect these
  colours.
* There is a finite list of low probes and a finite test after which
  the high points missing every listed support have a proper
  two-colouring.

In particular, if every high region needs at least four colours,
a finite list of low supports meets every red triangle sufficiently
high. This is a statement about ordinary, simultaneous triangles.
[Such triangles exist](../README.md) beyond every test. The two
alternatives are not claimed to be exclusive.

## Without three pairwise contacts among silent probes

If there are no silent probes, a finite list of low supports covers
some high region. Otherwise choosing a point arbitrarily high and
missing each prescribed finite list gives a silent probe by taking
an ultrafilter limit over the two finite tests.

If there is a silent probe S, colour ordinary points by whether they
hit S. Among silent probes the nonhitters form the class of S. Any
two hitters with a red contact would form three pairwise contacts
with S. Hence neither colour contains a silent pair with a red
contact. If the second alternative failed for this colouring, for
each high test and finite low list we could choose a monochromatic
red edge passing the test and avoiding the list at both endpoints.
Take an ultrafilter extending the filter of tails of these pairs of
finite tests. The two marginal probes are silent and high, and they
share a colour and have a joint red contact, a contradiction.

## With three pairwise contacts among silent probes

Let the silent probes be S₀,S₁,S₂. All six ordered comparisons are
red. Ordered triangles let us number the probes so that
[Sᵢ,Sᵢ₊₁] is positive and [Sᵢ,Sᵢ₋₁] negative.

Take **any** high probe K. Some Sᵢ hits K, by
[Triple.covers](../../CyclicCover.lean). To apply this version for
probes indexed by finite tests, one can take the three silent probes
directly as arbitrary ultrafilters and run its argument with these
ultrafilters. Here are details to avoid a change-of-index assumption.
The support of K is nonempty by [AtEnd.support](../../HighStar.lean)
and the ordinary hitting test. If all three miss K, choose p in its
support. p misses some Sᵢ since three red contacts from p to the red
triangle are impossible. Sample a generic x from Sᵢ, so p < x and x
misses K. The [tail lemma](../../TailForcing.lean) forces a whole
signed tail at x into K's support. That lemma depends only on the
support, which can be realized by a probe indexed by finite tests.
Choose x also having its two prescribed red signs to the other two
S probes. One of those probes lies in the forced tail, contrary to
the assumed misses.

By a rotation and, when necessary, reversing red together with
reflecting the indices, suppose [S₀,K] is positive. The calculation
below forces

    [K,S₀] = −1,   [K,S₂] = +1.

Thus K misses S₁. Restoring the original names, K has exactly one
miss, say Sᵢ, and sends sign d to Sᵢ₊d for d = ±1. This is the
assertion for the entire high end, including probes with outgoing
crossings. [SilentColours.lean](../../SilentColours.lean) proves
the corresponding assertion for the silent subfamily in Lean.

Give K colour i. Two probes of the same colour cannot have any joint
red contact since they have the same red sign to a common target.
For probes of different colours, sampling the third S probe after
a joint red contact forces its sign by cyclicity. Thus every such
contact is oriented by cyclic successor. The three labels to the S
probes are measured by fixed ordinary sets. Colour ordinary points
by the same test, assigning any exceptional rows arbitrarily. A
wrongly coloured red arrow arbitrarily high would give a forbidden
joint red contact on taking the two marginals. This proves the first
alternative.

## Finite check

Run `python3 -B spread.py`. The expected output is `53268 503`.
The script regenerates 53,268 clauses and checks 503 extra clauses
by reverse unit propagation before deriving the final conflict.
It imports only the elementary triangle test and the proof checker
from [aligned.py](aligned.py), plus the label alphabets and standard
library modules. The certificate [spread.json](spread.json) is
untrusted.

Use the four high roots S₀,S₁,S₂,K, in that order. Add low companions
with returns at signs − for S₀, both signs for S₁ and S₂, and + for K.
At the positive companion of S₁ add a conditional high companion of
sign + with its return. Use the ordered triangles, joint triangles
and return-sign implications in the [alignment proof](README.md).
Only the first three roots must miss all low probes. Require [S₀,K]
positive and forbid the displayed conclusion. No assumption is made
on other ordered comparisons across the ends.
