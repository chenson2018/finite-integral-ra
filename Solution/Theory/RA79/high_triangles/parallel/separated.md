# Every reciprocal pair is separated

For **any** high probe H and low probe L with both [H,L] and
[L,H] red, there is a nonprincipal probe W with

    [H,W] = <,    [L,W] = >.

Brackets sample the left probe first. There is no restriction on
the two red signs. In particular each such H,L has sets forming a
[red rectangle](../rectangle/README.md).

## Proof

Suppose H,L have no separator. They have opposite ordered signs
by the [parallel pair argument](README.md). Use the orientation of
the [transfer theorem](../rectangle/transfer.md), choosing the ends
and naming the signs so a mixed return with middle W gives

    [H,L] = +,    [L,H] = −,    [H,W] = −,    [L,W] = >.

Take a negative conditional low companion N of H. By the
[separation theorem for companions](next.md), H,N have a
separator V and

    [H,N] = −,    [N,H] = +,    [L,N] = +,    [N,L] = −.

In particular [H,V] = < and [N,V] = >. The two finite tests
below give the following conclusions.

1. [W,H] = − and [W,V] = +.
2. With these signs, every high probe G with [G,H] = + is hit by H.

Choose a positive conditional high companion G of **W**. At each
ordinary point of W take a high target in sign + by the
[signed threshold lemma](../../TailIteration.lean). Sampling that
target after the point gives a high marginal G and a joint
positive comparison W to G. Since [W,V] = +, the
[return-sign rule](../alignment/README.md) gives [G,V] = >.
Indeed for a generic point w of W, its positive high target
lies above V by the rule at w. This mark passes to the marginal
G by taking V last.

Now [G,H] is red since its only possible blue value < would
contradict [G,V] = > and [H,V] = <. Sampling H after the joint
positive comparison W to G, with [W,H] = −, forces [G,H] = +.
By the second test H hits G. This is impossible on sampling H
**before** the same joint comparison, since [H,W] = −. This
contradiction proves the theorem.

## Verification

Run `python3 -B separated.py` here with standard Python. The
[checker](separated.py) regenerates the clauses and checks the
[certificate](separated.json) by [reverse unit
propagation](../matching/octahedron.py). The counts give test
number, clauses and intermediate deductions.

    0 44532 52
    1 26464 15

Use the [sampling rules](turns.md), including overlap on probe
rows in test 1. Begin with the following nine probes in order
from index 0.

    H  L  W  N  V  J  T  P  S

J is a negative conditional high companion at N and P a positive
conditional high companion at L. The corresponding mixed returns
have middles T,S respectively. In the first return H,W,L the
joint sign from H to L must be + by sampling N last. For H,V,N
sample H then N then V to obtain both joint blue sides. The
conditional comparison from H to N uses its own sampling. The
rules require only the separate joint comparisons and the
conditional mark implication at each middle.

Both tests impose the displayed comparisons and forbid every
column from separating H,L. Each entry (i,j,r,s) of `witnesses`
takes a joint blue side with the generic comparisons to every
column, then an ordinary witness receiving signs r,s from the
two samples. Use independent samples for the different witnesses.

* Test 0 denies the two signs in conclusion 1 together. At P
  take positive and negative conditional low companions at 9
  and 11, with return middles 10 and 12. On the joint side W,L
  take ordinary w < y with their generic comparisons to these
  first thirteen columns. Keep the actual positive high target U
  at y used to give P, with the labels of P to these same columns,
  as in the [companion calculation](next.md). Append U at index
  13. Check w < y against all fourteen columns, along with
  [y,U] = +. For each of the four pairs of red signs take an
  ordinary witness receiving those signs from y,w. The separate
  joint sides in `witnesses` may be sampled after U is fixed.
* Test 1 assumes the two signs from conclusion 1. Append an
  arbitrary high G at 9, a negative conditional low companion
  of G at 10 and its return middle at 11. Require [G,H] = +
  and [H,G] = <. No conditional relation between W and G is
  used in this test.
