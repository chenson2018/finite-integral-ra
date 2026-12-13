# Two successive ordered crossings are necessary

Choose either direction of blue as < in a nonempty representation
of 79₈₃. An ordered crossing is a red comparison [P,Q] between probes
at opposite ends, sampled first from P and then from Q.

**Theorem.** There are probes P,Q,R with ordered crossings from P to Q
and from Q to R. This conclusion allows P = R and does not prescribe
which end contains Q.

Assume the contrary. We use the [three-colour theorem](../nopath/README.md).
Each end has all three colours modulo three. On the same end the ordered
comparison of equally coloured probes is blue. Between different colours
its red sign is the second colour minus the first. Say a probe is active
in sign d when some crossing leaves it in sign d. An active probe has
a unique active sign. Two active probes at one end have the same colour
exactly when their active signs agree. Every crossing has an inactive
target by our contrary assumption.

## Aligning the two colourings

There are [crossings in both directions](../alignment/both.md).
Take a crossing 0 to 1 from high to low and a crossing 2 to 3 from
low to high. The numbers here are probe indices. Reverse red as needed
to make the first sign positive. Rotate the two sets of colour names
to give the first source colour 0 and the first target colour 1.

The two `align` tests, one for each sign d of the second crossing,
prove that the colour of probe 3 minus the colour of probe 2 is d.
Consequently **every crossing has sign equal to the colour difference**.
Indeed the first crossing fixes the relative rotation and the second
one was arbitrary. Now keep a low-to-high crossing fixed and vary the
high-to-low crossing. The same two tests apply to the varied pair,
reversing red and negating both sets of colours together if necessary.
Since the low-to-high crossing determines the relative rotation, the
result holds with the existing colour names.

## Colours of targets

At either end, every ordinary x has a target probe receiving each
red sign from x by the extreme neighbour property. The colour of a
target of a given sign is unique. Otherwise sampling two differently
coloured targets in order after x gives a red triangle with two
identical signs from x. If the positive and negative target colours
differ, the negative one is the successor of the positive one by
the same triangle test.

A generic ordinary sample x of a probe P of colour i therefore has
target colours i+1 and i−1 on its own end, in positive and negative
order. Indeed we can test one fixed representative of each of those
colours. The opposite-end target colours also form a fixed pair at
generic x, since there are only finitely many possibilities.

A conditional companion of P in sign d is obtained by sampling x
from P and then a target of sign d at x on the opposite end. Its
colour is the corresponding generic target colour. To see this, the
conditional target at x has that colour for generic x. Its own samples
have the prescribed pair of target colours on its end, and hence so
does the marginal. This argument uses only a finite partition and
works for any choice of conditional targets.

Take one conditional companion of each sign at P. The two `type`
tests establish the following alternatives.

* In type A the opposite-end target colours are i+1 and i−1.
* In type B, P is active in some sign s and hits **both** conditional
  companions with sign s. By alignment their colours are both i+s.

The tests take P as an arbitrary extra high probe, with the same
reference crossings and normalization as before. Reversing blue proves
the result for low P as well. These alternatives are disjoint and
determined by the generic colours, so the type B hit rule holds for
every conditional companion, even if only one sign is needed in a test.

## An ordinary witness

The remaining three tests use fixed high probes of colours 0,1,2
and fixed low probes of colours 0,1,2. Take an ordinary a from low
colour 0 and an ordinary b from high colour 1. We may arrange a < b.
Indeed at least one order of sampling this pair gives blue, because
two red comparisons in opposite orders would already be successive
crossings. The column restrictions give the indicated blue direction.

Choose the samples with their generic target colours at both ends,
and with their prescribed rows on a finite list of early probes.
The blue pair has an ordinary witness z with red arrows a to z and
z to b. We may now take further signed targets of a,z,b and add their
conditional companions and return middles. The rows of a,b agree
with the fixed probes only on the early list. On all columns, including
the later ones, their colours of targets still apply.

Here are the three exclusions. A colour restriction on a sign permits
that sign to be absent.

| Test | Colours allowed for negative active high probes | Colours allowed for positive active low probes | Extra assumption on the chosen low probe of colour 0 |
|---|---|---|---|
| source | 2 | 1,2 | none |
| first | 2 | 0 | type A |
| last | 0 | 1 | type B |

We now use these exclusions to finish. Reverse red if necessary to
have some negative active high probe and rotate colours to put it in
colour 2. Every negative active high probe has that colour. By
`source` a positive active low probe of colour 0 exists. Thus all
positive active low probes have colour 0, and by `first` every low
probe of colour 0 has type B.

More generally, whenever all negative active high probes have colours
in {k}, there is a positive active low probe of colour k+1, by rotation
of `source`. Reversing red and negating colour names shows that if all
positive active high probes have colours in {k}, there is a negative
active low probe of colour k−1. In particular positive active high
probes exist, since otherwise this implication for two different k
would contradict uniqueness of the low colour for that sign. Their
colour cannot be 2, already used by the opposite sign. It cannot be
1 either, since then both low signs would occur at colour 0. So it
is 0 and the negative active low colour is 2.

Now reverse red and replace each colour i by 2−i. The same hypotheses
of `first` still hold, so every low probe of original colour 2 also has
type B. Instead rotate the original colours by adding 1. The negative
active high colour becomes 0, the positive active low colour becomes
1 and a low probe of original colour 2 now has colour 0 and type B.
This contradicts `last`.

## Verification

Run `python3 -B palette.py` with the Python standard library. The
[checker](palette.py) generates the formulas and uses the unit
propagation verifier in [aligned.py](../alignment/aligned.py) on the
untrusted indices and intermediate clauses in [palette.json](palette.json).
The last three entries on each line give the total clauses, selected
clauses and intermediate clauses checked.

    align 1 74111 533 253
    align -1 74111 542 286
    type 1 142944 386 147
    type -1 142944 677 258
    source  385522 2620 1521
    first  270323 1388 582
    last  99240 622 358

Use the [return rules](../alignment/README.md) with red signs +1,−1
and blue signs +2,−2 for < and >. The checker uses ordered triangles,
triangles with each joint pair of a return and the return-sign rule
for ordered and conditional targets. Ordinary points can occur only
before probe samples. Activity refers to all crossings, so no witness
to activity need occur among the chosen probes.

For `align` and `type` take both conditional companions of each initial
probe. The helper `targets` applies the target-colour test to two
companions of one probe or to a companion and a fixed ordered target.
For generic x the two corresponding targets are both available at x.
In `align` forbid the claimed colour difference for the second
crossing. In `type` use index 4 for P and forbid both alternatives.

For the witness tests indices 0 through 5 are the fixed representatives,
high first, in increasing colour order at each end. The first list
in `options` selects ordinary targets. Code 4i+j uses ordinary point i
in the list a,z,b and target j in the order high positive, high negative,
low positive, low negative. A pair (k,d) in the second list adds a
conditional companion of sign d and its return middle. For k below
6 the parent is fixed probe k and the two added probes are early.
For k at least 6 the parent is the target with code k−6. The six fixed
representatives are always early. No distinctness of probes is required.
The variable `same` means type B and `targets` now also checks colours
of fixed probes hit by an ordinary point.
