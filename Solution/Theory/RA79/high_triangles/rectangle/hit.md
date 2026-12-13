# Every probe hits all its conditional companions in some sign

Take either end as high. A conditional low companion of a high H in sign
s is obtained by choosing, at each ordinary h, a low probe on the
s-neighbours of h and sampling it after h from H. The second marginal
is the companion. Write [P,Q] for the ordered label from P to Q,
sampling P first. A hit means a red ordered label.

**Theorem.** For each high H there is a sign s such that H hits
every conditional low companion of sign s. The hit itself may have
either sign. The same holds with the ends exchanged.

In particular there are no silent probes. A finite list of low
supports covers a high region, and a finite list of high supports
covers a low region. Indeed if no finite low list and finite test
worked, the complements of all low supports together with the high
tests would extend to a silent high probe. Here the support of P
consists of the ordinary points with red label to P.

## Proof

Suppose H misses a conditional low companion N₊ in sign + and N₋ in
sign −. Fix the choices giving these marginals. For each choice take
a mixed return with high endpoint below the middle and low endpoint
above it. Denote the middle marginals by W₊,W₋. By the
[direct two misses test](double_miss.md), at least one N hits H. Reverse red
if necessary so [N₊,H] is red.

For each sign s choose a conditional high companion Kₛ of Nₛ in
sign s and take a return with middle marginal Tₛ. These choices
fix nine columns in order

    H  N₊  W₊  N₋  W₋  K₊  T₊  K₋  T₋.

### Retaining the targets at an ordinary sample

At an ordinary x from H, write Uₛ for the actual low target chosen
at x in sign s. Write Vₛ for the middle probe obtained by taking
the chosen return with x fixed and just the low target sampled.
Then [x,Uₛ] = s, [x,Vₛ] = <, and there is a joint Vₛ < Uₛ.
The probe Vₛ is free. Indeed any one fixed middle would be below a
generic low sample, which is impossible.

For generic x and each of the nine fixed columns D we have

    [x,D] = [H,D],    [Uₛ,D] = [Nₛ,D],    [Vₛ,D] = [Wₛ,D].

For example let E be the ordinary set of points with prescribed
label [Wₛ,D] to D. By definition E belongs to Wₛ. Since Wₛ is the
marginal obtained by sampling Vₛ after x, for generic x the set E
belongs to Vₛ. The other equalities follow in the same way. Only
finitely many requirements are imposed. Fix such an x and append
the four columns U₊,V₊,U₋,V₋.

Now take an ordinary y from N₊. Since [x,N₊] = > we may require
y < x. Write A,B for the actual high target and middle at y used
in the choices giving K₊,T₊. Thus [y,A] = +, [y,B] = >, and
there is a joint A < B. Again B is free, since a fixed middle
cannot be above a generic high sample. For every one of the
**thirteen** columns D fixed before y, require

    [y,D] = [N₊,D],    [A,D] = [K₊,D],    [B,D] = [T₊,D].

This uses the same marginal argument, now with x already fixed.
Append A,B. No equalities of this kind are required on columns
chosen at or after the sample in question.

The [return-sign rule](../alignment/README.md) applies also at B.
Indeed B cannot be high since B is below y. It cannot be low
since the joint A < B would violate the extreme order on a finite
test, with A high. Thus B passes neither end filter. For an
ordinary p with [p,B] red of sign d, the signed neighbourhood
of p in that sign is blue linearly ordered. By
[signedBound](../../MiddleBounds.lean), the B samples are bounded
away from both ends of this chain. More explicitly, at either end
choose a finite test failed by B. The threshold given by signedBound
for this test and p separates generic B samples on the chain from
the final segment at that end. A high target of p in sign d is
therefore above B, and a low target of p in sign d is below B.
Taking a generic p on any row gives the rule for ordered targets.
We need no conditional version at B.

### Witnesses and verification

The ordinary blue pair x,y has witnesses receiving signs +,+ and
+,− respectively from x,y. Also take the coupled blue side N₊,W₊
and separately N₊,T₊. For each, sample the pair with its prescribed
rows to all fifteen columns and take an ordinary witness receiving
+,− in that order. The four witnesses are tested separately against
the columns. There is no requirement on comparisons among them.

The resulting finite test is contradictory. Run `python3 -B hit.py`
with the standard library and assertions enabled. The output gives
the generated clauses, retained clauses and intermediate deductions.

    43432 474 275

The [checker](hit.py) numbers columns from 0 in the displayed order
with the specified additions. Rows 15,16 are x,y and 17 through 20
are the four witnesses in order. It uses the
[sampling rules](../alignment/crossing.md). The function `last`
samples a column after a prescribed pair. For `joint` one can also
sample a row before the pair. Each use of `inherit` imposes the
marginal equalities on the specified initial columns. The
[certificate](hit.json) gives untrusted clause indices and deductions
checked by unit propagation using [aligned.py](../alignment/aligned.py).
