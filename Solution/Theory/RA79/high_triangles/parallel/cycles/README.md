# Directed cycles of red comparisons across the ends

Use the [mixed incidence table](../../rectangle/reciprocity.md).
A directed step from one end probe to the other here means
the ordered labels are + from the first to the second and −
in reverse order. Paths and cycles alternate the ends. A chord
is a red comparison between nonconsecutive vertices on opposite
sides. No restriction on same-end pairs is implicit.

* Opposite vertices on a directed square have identical
  opposite-end neighbourhoods.
* Directed chordless cycles of every even length
  from eight onwards are impossible.
* A hypothetical chordless directed ten-cycle would force the
  ordered comparisons of
  **all** end probes into five classes at each end.
  The ten-cycle also forces a five-class partition of the entire
  ordinary base, described below.

For the square, suppose a low probe sees the first high vertex
in red and misses the second high vertex. Use a separator for
this extra edge as well as for the four cycle edges. Test
`square` excludes the configuration. Rotate or exchange ends
to get both inclusions on both sides.

Tests `cycle8` and `cycle12` handle the two corresponding lengths.
Any longer chordless cycle contains a chordless directed path on
twelve vertices. This is excluded by `path12`.

## Lean proof

[DirectedCycles.lean](../../../DirectedCycles.lean) uses the eight-cycle
test and a stronger [eleven-vertex path test](../../../DirectedPath11.lean).
The first eleven vertices of a chordless cycle of length at least twelve
give such a path.

At length ten reverse the traversal and red sign if needed so that
[0,8] = + implies [0,2] = −. This is possible because failure gives
[0,8] = +, which becomes [0,2] = − on reversal. Use the ten cycle
separators and choose targets of both signs at each end for just one
arbitrary ordinary point. [DirectedTenTypes.lean](../../../DirectedTenTypes.lean)
forces one of the five patterns of hits and separator marks needed
for the [pentagon contradiction](../../../DirectedTenEnd.lean). This
proof avoids the intermediate list of 50 tables below.

## The ten-cycle

Number the cycle from 0 to 9, high first, travelling in the
positive direction. Add an arbitrary high and an arbitrary low
probe. Test `ten` leaves only the following 50 possible ordered
tables from these twelve probes to the ten cycle vertices.

There are two choices of orientation r. The same-end entry from
i to j is determined by u, where u = r for i even, −r for i odd.

* If u(j−i) is 2 modulo 10, the entry is −u.
* If it is 4 modulo 10, the entry is u.
* Otherwise the entry is blue, < for a high target and > for low.

The ordered labels across the two ends are already prescribed.
Each added probe has the row of one of the five cycle vertices on
its side, giving the factor 25. The orientation is fixed by the
original vertices, independently of the added probes. By reversing
red and reversing the numbering we can take r positive.

Write Hᵢ for vertex 2i and Lᵢ for vertex 2i+1 with indices modulo
five. Every probe has a unique class given by its row on these
ten vertices. The prescribed comparisons hold between **arbitrary**
probes of the classes. Indeed, replace one cycle vertex by any
probe of its class. The mixed contacts are unchanged in redness
by reciprocity. The signs in the reverse order also agree. To see
this last point without assuming sign reciprocity, at a new high
probe X of class Hᵢ sample first one of the two neighbouring low
roots, then X, then the other low root. The two low roots have
one ordered red comparison. When that order starts at the first
root, cyclicity forces its sign to X. For the other root, sample
the two roots in the red order and X last, forcing its sign as
well. The same argument works for a new low probe. Thus the
replacement is again a directed cycle. Its orientation is fixed
by the untouched roots. The class of any probe is determined by
the mixed entries to the four or five untouched opposite roots,
since any two distinct mixed supports differ in at least two
places. This proves the assertion by replacing the target of the
desired comparison.

## Ordinary points in the ten-cycle case

For an ordinary point p take four target probes, high positive,
high negative, low positive and low negative. These are probes
concentrated on the respective signed neighbours of p. Use the
[extreme neighbour property](../../../Returns.lean). Denote their
classes by q. Let v be the ordered labels from p to the ten
original vertices in order H₀ through H₄, then L₀ through L₄.

Apply these tests to p.

1. Every ordered pair of targets or roots must make a legal
   triangle when sampled after p.
2. For each mixed incidence h,l take a separator W. If p has
   blue mark > there, p hits h by the triangle with h,W.
   Likewise < forces a hit to l. If the mark is a red sign d,
   the [sign rule](../../alignment/README.md) gives the high
   target of sign d mark > and the low target of sign d mark <.
   Thus these two targets hit h and l respectively.

The first pass in [rows.py](rows.py) uses only q. If p hits h or
l, its class must occur in q on the respective side. Indeed the
five classes on either side have at least one ordered red comparison
between every two distinct classes. Two targets of the same sign at
p cannot have such a comparison. For the second pass use v itself
to check the hits. The 246 initial vectors v and five candidate
tuples q give just five pairs (q,v).

For a point of type i the vector v is the row of Hᵢ, also the
row of Lᵢ₊₁. Its tuple q is

    Hᵢ₊₂, Hᵢ₊₁, Lᵢ, Lᵢ₋₁.

Any actual choice of targets gives this same tuple. Replacing any
root by a probe in its class therefore leaves the type unchanged
and gives the indicated comparison to that probe. Each type is a
blue chain since its points have a common signed target. Every
Hᵢ and Lᵢ₊₁ concentrates on the corresponding type by their rows
to the ten fixed roots. The red signs between ordinary types i
and i+1 can only be negative from i to i+1, by comparing both
points to Hᵢ₊₂.

## The contradiction

Write Sᵢ for the separator chosen for Hᵢ,Lᵢ and Tᵢ for the one
chosen for Hᵢ,Lᵢ₋₁. The same mark tests just used force the
following values for **every** ordinary x of type i.

    [x,Sᵢ] = [x,Tᵢ] = <,
    [x,Sᵢ₊₁] = [x,Tᵢ₊₂] = >.

The last loop of [rows.py](rows.py) checks these four statements.
For instance, at S₀ the type 4 row misses L₀ and neither sign
has a high target hitting H₀. This forces the mark >. At T₀ the
type 3 row misses L₄. The positive high target H₀ misses H₀,
and the negative low target L₂ misses L₄. So here too the only
possible mark is >.

Thus a blue step x < y cannot increase type by one or two modulo
five. Otherwise draw the corresponding separator after both points
to get a blue cycle. A negative red step cannot increase type by
four, by the red restriction above. This is the forbidden pattern
of [noPentagon](../../../Arrows.lean).

Explicitly, take distinct points of the same type. Choose a path
of two negative red steps through the first point and a path of
two forward blue steps through the second, with common initial
and final points. The two choices of endpoints are mixed witness
requests on the given pair. Each step must have the same type
difference on both paths. A negative red step excludes zero and
four, and a forward blue step excludes one and two. This leaves
only three for each step. The total difference is one. The chord
of the paths must be forward blue or reverse negative red, both
excluded by this difference.
[CyclePentagon.lean](../../../CyclePentagon.lean) proves this
last deduction from the type labels, allowing either naming of
the red signs.

## Verification

Run `python3 -B check.py` with python-sat, or add `--stdlib` to
use standard Python. Run `python3 -B rows.py` with standard Python.

The [checker](check.py) uses [ordered sampling](../turns.md)
and a separator for each red edge. For every cycle or path edge
sample its endpoints in order and then its separator. This gives
both joint blue sides and the joint red sign. Zero in the sign
field of the extra edge in the square test skips the joint red
test, keeping both blue sides. For the two twelve-vertex tests
use overlap on probe rows. Only the eight- and ten-cycle tests
request witnesses, in each case on each coupled blue side with
each pair of red signs received from its endpoints. In the ten
test impose mixed reciprocity of redness for all twelve probes
and exclude all 50 listed tables. Each proof uses reverse unit
propagation. The outputs give generated clauses, retained clauses
and intermediate deductions, then the ordinary row counts.

    square 9720 50 29
    cycle8 193728 17233 20427
    cycle12 207768 12885 31912
    path12 179862 14610 30486
    ten 453330 24432 18803
    246 5 5
