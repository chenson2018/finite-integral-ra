# Every input of the same colour lies below the mixed return middle

Use the [six types and cyclic signs](../README.md). Write dᵢⱼ = 1 if
j = i+1 modulo three, and 2 otherwise. Label 3 is < and label 4 is >.
An ordered entry [X,Y] samples X first. All probes here are nonprincipal.

For a high probe H of type ij and a sign s, sample h from H, then
l from a low probe chosen for this h with label s from h. Choose any
w satisfying h < w < l for that pair. Denote the second and middle
marginals by L and W. The marginal L is low. Call the choice canonical
when s = dᵢⱼ. For **either** choice of s the following is forced.

| High probe X | Ordered label [X,W] |
|---|---|
| Type ia | 3 |
| Type ai | 4 |
| Type ab with i outside {a,b} | 3−dₐᵦ |

## Bounds that also apply to other couplings

First allow any joint h < w < l with high H and low L. The middle
is nonprincipal since h tests every fixed point. It has an ordinary
upper bound and an ordinary lower bound in the generic sense by
[boundedMiddle](../../MiddleColour.lean) and its dual. Write m(X) for
[X,W]. Use the [middle rules](../transitive/README.md) and their duals.
In particular m(X) = 4 for high X implies X hits H. Some high probe
has mark 4, and it hits every high probe of mark 3, so each latter probe
has input i. If an ordinary x sees W by a red sign r, every high probe
in the signed r-neighbourhood of x has mark 4 and every low probe there
has mark 3. The same implications apply to ordered comparisons from any
probe in place of x by taking a generic sample first.

For X of type ai a red mark r is impossible. For generic x from X
every high probe in that signed neighbourhood must have input i by
ordinary uniformity and must hit H by its mark 4. No probe of input i
has output i. Mark 3 is impossible as well. For type ab avoiding i the
mark is red, and comparison with type ba forces 3−dₐᵦ by cyclicity.
For X of type ia only 3 and dᵢₐ remain. Indeed generic x has a high
neighbour of sign 3−dᵢₐ of type ab, where b is the third colour, by
the [generic profile argument](../transitive/README.md). It has a red
mark and so cannot have mark 4. This rules out 3−dᵢₐ at x.

## Verification

Run `python3 -B marks.py` here with ordinary Python 3. The output is

    same type False canonical True nodes 55
    same type True canonical True nodes 83
    same type False canonical False nodes 101
    same type True canonical False nodes 151

Rename colours, reversing all red signs if needed, to give H type 01
and d₀₁ = d₁₂ = d₂₀ = 1. Take X arbitrary of type 01 or 02. The test
requires [X,W] to be its remaining red possibility. It uses the
canonical cases first. In the other cases it imposes their conclusion
on auxiliary canonical returns. The probes need not be distinct.

In `problem`, primary indices 0 and 1 are H and X. Add one representative
of each missing type, in the order in TYPES. Each entry (a,s) in
`returns` takes a fresh low neighbour of sign s after the primary probe
a and forms a middle as above. The first is the return being tested.
From its low probe L take two further returns. For generic l sample a
high probe in each signed neighbourhood of l, then choose its return
middle between the high and low points. The high marginals can have
any of the six types, recorded by separate variables. Their marks
towards all middles and all marks towards these two additional middles
satisfy the bounds above. The earlier canonical conclusion is used
only on returns sampled high first.

Each ordered label has its own variable. Sampling high last excludes
4 and sampling low last excludes 3. A diagonal entry must be blue by
taking three successive samples. All ordered triples satisfy the
triangle rule, including repeated probes. For the three joint pairs
of each return we can also sample a third probe before or after the
pair. Finally, when a parent sample sees a middle with sign r, its
chosen child of sign r has mark 4 if high and 3 if low. This uses
the conditional probe chosen for the parent point, and then passes
to its marginal. It holds even for the middle formed using that child.

The checker projects allowed tuples for each constraint onto each
variable, repeats to stability, and if necessary branches on every
label or type of a remaining variable. Projection may ignore equality
of repeated positions, which only weakens pruning. Every branch ends
with an empty domain or impossible constraint. No satisfiability solver
or unverified table of forced labels is required.
