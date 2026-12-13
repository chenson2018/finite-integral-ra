# A low probe cannot be jointly red to a high triangle

Fix either direction of blue as < in a nonempty representation of
79₈₃. Write [X,Y] for the generic label when sampling X first and Y
second. A joint red contact means an ultrafilter on red pairs with the
given marginals.

**Theorem.** Suppose X,Y,Z are high probes with pairwise joint red
contacts. No low probe L has joint red contacts to all three.
The six pair couplings may be chosen independently and with arbitrary
signs. In particular the theorem applies to a fully ordered high
triangle, since an ordered red entry gives a joint red contact.
The conclusion also applies with the ends interchanged.

In ordinary terms, there are sets belonging to X,Y,Z such that no
ordinary point in some low region has a red neighbour in each set.
Otherwise for each choice of sets and finite low test take a point
passing the test with the three red contacts. Take a limit over
enlargements of the test and refinements of the sets. Its three
red-edge projections give the forbidden common low partner.

## Proof

Use the [return and sampling rules](README.md), with signs +1 and −1
for the two red directions, +2 for < and −2 for >. Number the high
probes 0,1,2 and the common low partner 3. On each of the six pairs
choose a sign of joint red contact. Use a separate mixed return for
each contact to 3. In a return with high endpoint h and low endpoint
l, the middle w satisfies h < w < l in the joint sampling.

Reverse red if necessary so at least two of the signs from the high
probes to 3 are positive. The three chosen signs among the high probes
form a tournament, with arrows in the positive direction. Number its
vertices so that the arrows include 0 to 1 and 1 to 2. The sign from
0 to 2 is positive in the transitive case (`linear`) and negative
in the cyclic case (`cycle`). The transitive case is possible in
this test because the three couplings need not give one simultaneous
triangle. In the cyclic case rotate to make the sign from 2 to 3
negative if there is a negative sign. These choices give the six
cases below.

### Conditional companions

Run `python3 -B common.py` in this directory using only the Python
standard library. In `cases`, option 2i chooses the positive
conditional companion of root i at the opposite end, and 2i+1
chooses the negative one. These options apply to i from 0 through 3.
For a previously selected option u below 8, options 8+2u and 9+2u
similarly choose the positive and negative conditional companions of
its new probe. Each choice has its own mixed return. The sign of the
choice is measured from the parent. The sign in `returns` is measured
from high to low.

A red mark [i,w] = r forces all high targets of i of sign r to have
mark −2 and all low targets of that sign to have mark +2, by the
[mixed return rule](../../MixedSamples.lean). It applies to each
conditional companion too. At a generic ordinary first sample x
from i the mark is r. The signed target probe chosen at x has the
forced mark, so its samples give the same mark in the marginal.
The original three joint contacts to 3 need no conditional assumption.

### Ordinary witnesses

For each selected blue side of a mixed return, choose an ordinary
pair x < y in its joint coupling. Choose x,y with the generic labels
of their respective probes to **every fixed probe of this test**.
This is possible because the list is finite and the two marginals
are prescribed. At either sign d, the blue pair admits an ordinary
witness z receiving sign d from both x and y. Sampling any fixed
probe k after these points gives two legal triangles. For example
if x was sampled from i the labels on x,z,k are d, [z,k] and [i,k].

Options 24+4i and 25+4i use the first blue side of the return from i
to 3, with d positive and negative respectively. The next two options
use its second blue side. These witnesses can be chosen independently.
They need no comparison to one another.

### Verification

The function `problem` introduces a label from each probe or witness
row to each probe, including middles. All labels are diversity labels
since the probes are nonprincipal. A high column omits −2, and a low
column omits +2. Diagonal labels are blue by taking three successive
samples. We test every ordered triangle, including repeated indices
with fresh samples. For each prescribed joint pair, `joint` also
tests triangles obtained by sampling a further probe before or after
the pair or an ordinary witness before the pair. This applies to
each high pair and each side of every mixed return.

The file `common.json` supplies untrusted clause indices and additional
clauses. Selecting only the indexed clauses weakens the assumptions.
For each additional clause the verifier `checked` in
[aligned.py](aligned.py) assumes its negation and checks a conflict
by unit propagation before using it. A final conflict without extra
assumptions proves the case. The last three columns count the original
clauses, those selected and the additional verified clauses.

    linear +++ 31753 358 204
    cycle +++ 84616 947 352
    cycle ++- 300565 1974 871
    linear ++- 120207 1172 611
    linear +-+ 158265 1363 508
    linear -++ 241265 1678 780
