# The signs around an induced mixed six-cycle

Take high probes H₀,H₁,H₂ and low probes L₀,L₁,L₂. Suppose that
the mixed contacts between them form precisely the six-cycle

    H₀ L₀ H₁ L₁ H₂ L₂ H₀.

A contact means any of the equivalent conditions of
[reciprocity](reciprocity.md). In particular it includes a joint
red comparison. We make no assumptions on comparisons within
either end.

**All six red signs are uniform and run around the cycle in one
direction.** More explicitly, reverse red if necessary to arrange
[H₀,L₀] positive. Then every joint comparison from Hᵢ to Lᵢ is
positive and every joint comparison from Lᵢ to Hᵢ₊₁ is positive,
with indices read modulo three. One can simultaneously restrict
each probe to one of its sets so these signs hold throughout the
six ordinary rectangles.

**No high probe has contacts with all three lows**, and dually
for low probes. Any high probe with two of these contacts must
therefore agree on the three lows, including the uniform red
signs, with the Hᵢ having those contacts. Indeed it can replace
Hᵢ in the induced cycle. The orientation agrees by the unchanged
edges. Again the dual holds.

## Finite tests

Use [the sampling rules](../parallel/turns.md) without overlap.
The first six columns numbered from zero are the three highs
then the three lows, in subscript order. Number the six contact
pairs as

    (0,3) (0,5) (1,4) (1,3) (2,5) (2,4).

Require both orders of all mixed comparisons to agree on whether
they are red, by reciprocity. For a selected pair take a separator.
The endpoints can be sampled before the separator to give the
two joint blue sides. In `returns`, zero in the last field tests
these sides and skips the separate joint red sign. Apply the
return-sign rule at each separator.

* Test 0 takes separators for all six pairs. At each of the six
  original columns add conditional targets at the opposite end
  in both signs, omitting only the positive choice at H₀. Each
  such target is followed by the middle of a mixed return, and
  must be hit by its parent since they are jointly red. Normalize
  [H₀,L₀] to positive and deny that all twelve ordered hits read
  as the specified directed cycle.
* Test 1 uses the directed ordered hits. It tests a joint negative
  comparison from H₀ to L₀, sampling another column after that
  pair or a row before it. Take only separators for pairs 1,3,4.
  The conflict excludes the opposite joint sign. By relabelling
  the cycle, this holds for each edge. For an edge traversed from
  low to high, one can also reverse red and number the cycle in
  reverse order starting at its high endpoint.
* Test 2 adds a high probe hitting all three lows and a single
  separator for this probe and L₂, at indices 6,7 respectively.
  Use the directed ordered hits. No witnesses are required.

In tests 0 and 1, on each blue side at each selected separator
take ordinary witnesses receiving all four pairs of red signs
from endpoint and middle. Sample the two points with their generic
rows to all columns, using separate samples for each witness,
and check the witness with every column sampled last.

The uniformity conclusion follows from the exclusion of every
other joint label. Each contact already has a red rectangle.
If it had no subrectangle of the prescribed sign on sets in the
two probes, pairs of the other sign would meet every product of
sets in those probes and admit a joint ultrafilter. Intersect
the finitely many sets at each vertex to conclude.

Run `python3 -B hexagon.py` with standard Python. The
[checker](hexagon.py) reconstructs the clauses and verifies the
[certificate](hexagon.json.gz) by
[unit propagation](../matching/octahedron.py). The counts give
the test, generated clauses, retained clauses and deductions.

    0 844605 4411 2207
    1 26577 234 168
    2 4802 88 42
