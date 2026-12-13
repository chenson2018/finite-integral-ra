# Without two successive crossings, both ends have three cyclic colours

Use either direction of blue as forward. Write [P,Q] for the comparison
obtained by sampling P first and Q second. A hit is a red comparison.
A crossing is a hit between a high and a low probe in either order.
Suppose there are **no two successive crossings**, meaning no P,Q,R
with crossings from P to Q and from Q to R. This includes P = R.

Then the high probes fall into three nonempty classes numbered modulo
three. Two in the same class miss one another. Between different classes
the ordered sign is the second index minus the first. Every joint red
comparison also obeys this rule. The same conclusions hold on the low
side. For now the choice of colour zero at each end is independent.

The finite part uses four tests. Run `python3 -B colour.py` with standard
Python 3.10 or later. The last three columns give the generated clause
count, the number selected and the number of additional clauses checked
by reverse unit propagation. The [replay procedure](../matching/octahedron.py)
then requires a final contradiction by unit propagation. The compressed
certificate supplies only untrusted indices and clauses.

    equal 1382677 1355 522
    opposite 1382677 1304 705
    oneway 572203 519 310
    twins 851829 3160 1624

## Argument

A probe is active in sign d if it sends some crossing of sign d.
Choose high probes X,Y, allowing repetitions. The first two tests
assume X is active in sign + and choose a low probe receiving this
sign from X.

* In `equal`, Y is also active in sign +. The test excludes a hit from X to Y.
* In `opposite`, Y is active in sign −. The test excludes a miss from X to Y.

In each case choose a low target of Y witnessing the specified activity.
By red reversal, and blue reversal for the low end, two active probes
at one end hit one another precisely when their signs differ. In
particular each probe is active in at most one sign by taking X = Y.
Thus activity splits a subset of the probes into two independent sets.

Now suppose X hits Y but Y misses X. By
[Silent.reverseHit](../../OneWay.lean) X is active. Take its active
sign positive by reversing red and choose a low probe receiving this
sign. The test `oneway` contradicts these data. In this test
`active(i,d)` represents activity with respect to **all** probes.
A crossing displayed in the table implies activity of its source
and inactivity of its target. One-way hits imply activity of the source,
and the two preceding tests constrain pairs of active probes.
Activity need not have a witnessing target in the finite table.

Consequently at each end all ordered hits are reciprocal as to
redness. Suppose X misses Y and Y misses Z, but X hits Z, choosing its
sign positive. The test `twins` excludes this using only reciprocity
of high hits and absence of reciprocal crossings. Hence missing one
another is transitive. Every probe misses itself by the ordered triple
rule, so missing is an equivalence relation.

The [ordered triangle theorem](../ordered_triangle.md) provides three
different classes. On any three classes all six ordered signs are
forced by one of them, by applying the red triangle rule in each
sampling order. No fourth class is possible since the first probe
would send the same sign to two different classes. Replacing any
representative preserves the signs by using the other two as fixed
references. This proves the cyclic description. Two probes from the
same class have no joint red comparison since they send the same
sign to a fixed representative of another class. A joint red comparison
across classes has the claimed sign by sampling a representative of
the third class last.

## Details of the finite tests

Use the [return rules](../alignment/README.md) and
[overlap implication](../../CrossOverlap.lean). Labels are +1, −1
for red and 2, −2 for forward and reverse blue. Start with X,Y
(and Z for the last test) followed by the specified low targets
and their return middles. For each end probe choose a conditional
opposite-end companion in each sign, using the specified target if
already available. Repeat at the newly added end probes. Each
companion gives a joint red pair H,L and two joint blue sides H < W,
W < L with W a return middle. A fixed ordered target can be taken
as a conditional companion because generically the first point sees
that probe in the desired sign.

Test ordered triples and comparisons with a joint pair sampled before
or after another probe. A red mark d to W forces each high target of
sign d to have mark −2 and each low target to have mark 2, including
conditional companions. If two rows hit distinct pairs of the three
columns H,L,W with the signs in the overlap implication, use its
forced comparison. The first two tests forbid two consecutive
crossings directly.

These first two tests use additional ordinary witnesses on the
columns present before the last expansion. For each return there
and each endpoint J, the joint blue side between W and J requires
a common red neighbour of either sign. For opposite signs a,b from
W,J to a witness, use the ordered pair W,J if its label permits it.
A guard disables the requirement when the ordered label forbids
the witness. Each new row can be taken separately. Choose an
ordinary pair with the required label and with both rows matching
the probes on all these finitely many columns. Such pairs exist by
the marginals. Take the prescribed witness in the representation
and read off its comparisons to the columns. If the guard disables
the demand, any ordinary point supplies a row. The witness is only
sampled before probes, and the comparison of two extra rows is
never used.
