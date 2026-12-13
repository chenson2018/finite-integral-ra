# Exclusion of cyclic signs when all six high types occur

Run `python3 -B cyclic.py` with Python 3.10 or later. The check uses the
standard library. The expected output is

    72 255 48
    0

We use the [six-type setup](../transitive/README.md) through the
definition of the tournament. In this case the signs are cyclic. Name
the colours so that dᵢⱼ is 1 when j = i+1 modulo 3 and 2 otherwise.
A high probe of type ij has input i and output j. Use the [mixed return
result](../marks/README.md) for this tournament.

## The partial-colour rule

Write p[i,j] for the set of labels from a fixed ordinary point x to
all probes of type ij. A hit means a red label. Suppose x hits a high
probe H of input i with sign c and misses another probe X of input i.
Choose the mixed return for H with sign 3−c. In detail, take h from H,
then l from a low probe chosen for that h with label 3−c from h, and
choose w with h < w < l. Write L and W for the low and middle marginals.
Both signs are available in the mixed return result. We need that result
even if X and H have the same type.

The label from x to W is exactly 3−c.

* It cannot be 4, since x misses X and [X,W] = 3 would give a blue
  cycle by sampling x, X, W in order.
* It cannot be 3, since x < W and the joint comparison w < l would
  force x to hit L. Indeed if x misses L, then l < x generically.
  Yet x cannot hit L, as the joint pair h,l has signs c from x to h
  and 3−c from h to l, incompatible with a red triangle.
* It cannot be c, since then H would have mark 4 at W by
  [aboveMiddle](../../MiddleColour.lean), whereas [H,W] = 3.

The same lemma now says that every high probe seen from x with sign
3−c has mark 4 at W, hence output i. This holds for every hit of x of
input i whenever x misses some probe of that input. The middle used
in this deduction may depend on the hit. Only the resulting constraint
on p is retained.

The function `possible` enforces this rule along with occurrence of
both signs and the red triangle restrictions from the [profile
argument](../transitive/README.md). The function `edge` uses the same
red and blue edge restrictions as there. Their proofs use the
reciprocal signs dᵢⱼ and work for either tournament. In particular,
the blue restriction uses a return to a fixed ordinary point and
does not require it to be a mixed return.

## Three fixed middles

Independently of the preceding choices, fix one mixed return per input
i, with either sign and any high probe Hᵢ of that input. Write Wᵢ,Lᵢ
for its middle and low marginals. We need no joint sampling assumption
between these three returns. Attach to each ordinary profile the
three marks mᵢ(x) from x to Wᵢ.

* Mark 4 requires x to hit **every** high probe of input i, since each
  has ordered mark 3 at Wᵢ and a miss would close a blue cycle.
* A red mark d requires all high probes seen from x with sign d to
  have output i by aboveMiddle.
* If both red signs occur at input i then the mark is 4. A red mark
  is impossible by the previous rule, since input and output differ.
  To exclude mark 3, note that every high probe Q of input i hits Lᵢ.
  In fact [Q,Wᵢ] = 3, and sampling Q before the joint pair w,l rules
  out a miss to Lᵢ by the blue cycle. If mᵢ(x) = 3 then x hits Lᵢ by
  the same argument. Now sample x, Q, Lᵢ in order for each Q of input
  i seen by x in red. All such signs from x to Q must be opposite
  to the fixed sign from x to Lᵢ, contradicting occurrence of both.

These are the tests in `marks`. Each ordinary edge obeys the triangle
rule with each separate mark, since the two endpoints can be sampled
before the corresponding Wᵢ. The profiles of generic samples of high
type ij lie in the two-element list `H[i,j]` by the same signed
neighbourhood argument as [before](../transitive/README.md). In
addition, with k the third colour, their marks satisfy

    mᵢ = 3,   mⱼ = 4,   mₖ = 3−dᵢⱼ.

This is exactly the table in the mixed return result, applied to the
three fixed returns. Each of the three statements holds generically
for the **same** high probe, so all hold simultaneously on a generic
sample. The mask G in the checker enforces them.

## Witness checks

The [ordinary and rooted witness checks](../transitive/README.md)
work unchanged with the attached marks. In particular when an
ordinary point has a label in its entry p[i,j], we may sample a high
probe of type ij giving that label and use a sample with the prescribed
marks. If there is a fixed root, this same sample must have an allowed
label from the root as well. No identification of the high probe with
any one of the probes Hᵢ used in fixing the middles is assumed.

The 72 ordinary profiles give 255 choices with marks. Witness pruning
leaves 48. A pass over these profiles as possible roots followed by
witness pruning leaves none.
