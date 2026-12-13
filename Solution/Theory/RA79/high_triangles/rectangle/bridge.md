# A single middle for the entire rectangle

**Theorem.** In a nonempty representation there are a high probe P,
a low probe Q and a nonprincipal probe W with

    [P,W] = <,     [Q,W] = >.

The brackets denote ordered sampling with the first probe drawn
first. Thus some set A in P and some set B in Q satisfy the following
ordinary conditions.

* Every pair across A,B is red.
* A,B and a third set C in W are disjoint blue chains.
* For **any finite** subsets of A and B there are infinitely many w
  in C with x < w < y for every selected x in A and y in B. One can also
  require w to lie between two fixed ordinary bounds independent of
  the finite subsets.

In particular A,B meet every high and low test respectively. The
point w is allowed to depend on the finite subsets.

## Proof

Take the [reciprocal pair](../reciprocal.md) H,L. If the signs
are equal then the [direct argument](../parallel/README.md) gives
the result with P = H and Q = L.

Otherwise reverse red if necessary so [H,L] is positive and [L,H]
negative. For a joint red pair h,l from these probes take an ordinary
return h < w < l, and write W₀ for its middle marginal. Call [X,W₀]
the mark of X. The possible marks at H are < and −, and those at
L are > and +. Indeed H cannot be above the middle since it misses
itself, and a positive mark would send its positive target L below
the middle, forcing L to hit itself. The argument at L is dual.

If the two marks are blue we are done. Otherwise exchange the ends
and reverse both blue and red if necessary so the mark at H is −.
Take an [ordered triangle](../ordered_triangle.md) on this high end.
The two finite tests described below show that **some** return middle
in the resulting finite configuration has a high probe marked < and
a low probe marked >. The probes need not be H,L. Reversing blue
back exchanges the two probes in the conclusion.

Every return middle is nonprincipal and has fixed upper and lower
bounds by [MixedSamples](../../MixedSamples.lean). Choose A,B on
which the comparisons with W have the prescribed marks. Restrict
both sets to their respective extreme regions for the finite test
of [uncovered](../../Extremes.lean). For x in A and y in B, a
sample from W gives x < w < y, so y < x is impossible. A test point
blue to both lies above y and below x, excluding x < y as well
as equality. This step is proved as
[redRectangle](../../UniformRed.lean). The requirements on w for
both finite subsets and both bounds hold on a single member of W
by finite intersection, giving infinitely many choices.

To get the three chains, first observe that P and Q hit each other
since every pair across A,B is red. Also W hits at least one of
P,Q. Otherwise [W,P] = < and [W,Q] = >, so the triples W,P,W
and W,Q,W require opposite blue directions for [W,W]. That entry
is blue by nonprincipality and the impossibility of three successive
samples with one fixed forward red sign. Whenever a probe hits
another, restrict to samples with that fixed red sign towards the
second probe. Any two such samples have a common target of that
sign, so they cannot be red to each other. The remaining blue order
is transitive by the triangle rule. Apply this to all three probes.
Choose bounds p,q with p < w < q on a member C of W. Restrict A
to points x with x < q false and B to points y with p < y false,
using the respective end tests. This makes both disjoint from C.
See [commonMiddles](../../CommonMiddles.lean) for the Lean proof.

## Reproduction

Run `python3 -B bridge.py` here with the Python standard library.
In each row the counts are the number of clauses generated, the
number selected from these and the number of additional clauses
verified by reverse unit propagation before the final conflict.
The selection and additional clauses are untrusted. The script
uses the [same replay routine](../matching/octahedron.py) as the
calculation on two matched triples.

    positive 6257730 5424 3352
    negative 6257730 5921 3273

Probes 0,1,2 are H,L,W₀. Probes 3,4,5 are the ordered triangle with
sign d from 3 to 4 and from 4 to 5, and −d from 3 to 5. The two
tests take d positive and negative. Starting with the negative low
companion at H and the positive high companion at L, add a return
for each. These are columns 6 through 9. The original L and H
serve as the other companions of H and L, since a fixed ordered
target can also be sampled after the first point. The first return
is used only for its three joint comparisons and the general rules
at a middle. The two ordered hits give their own mark implications
at every middle, regardless of which joint sample made that return.

For the triangle and the two new companions add both signs of
conditional companions across the ends, with their returns. This
brings the total to 30. Repeat at the ten new end probes, giving
70 columns. Apply the [sampling and return rules](../alignment/README.md)
and [overlap rule](../../CrossOverlap.lean). On the first 30 columns
apply the [ordinary witness tests](../nopath/README.md) on every
joint blue side. They require both signs of common red neighbour.
For opposite signs they use the ordered comparison with the middle
first, requiring a witness only if that label permits the demand.
The final loop forbids the desired pair of marks at every return
middle. A conflict for each orientation proves the result.
