# A colouring from an induced mixed six-cycle

Consider the bipartite graph on high and low probes with edges
given by [mixed red contact](reciprocity.md). The colouring below is proper except possibly for a pair with
disjoint sets of hit ends. This leads to the
[structure theorem](hexextra.md) and then the
[exclusion of the six-cycle](hexfinish.md).

Suppose there is an induced six-cycle and write the cycle in order as

    H₀ L₀ H₁ L₁ H₂ L₂ H₀.

The H vertices are high, the L vertices low. By
[the orientation test](hexagon.md) we can choose red signs so
each ordered comparison along this list is positive, and each
reverse ordered comparison is negative. Only test 0 there is
needed. Indices below are taken modulo three.

## A colouring of the ordinary points

A signed hit of an ordinary point x is a red label [x,P] to one
of the six probes P. Put the twelve possible signed hits into
three classes. Class i contains the following four.

    Hᵢ positive,  Hᵢ₋₁ negative,  Lᵢ negative,  Lᵢ₊₁ positive.

We use four finite tests described below.

* Test 0 says every ordinary point has a signed hit.
* Test 1 excludes simultaneous hits of x to H₀ positive and
  L₁ negative.
* Tests 2 and 3 exclude a red edge of either sign from x to y
  with x hitting H₀ positively and y hitting H₂ negatively.

Whenever x has hits at **both** ends, all its hits belong to a
single class. To check a high and a low hit at x, normalize the
high hit to H₀ positive by rotation, and if necessary reflect
the cycle and reverse red. The reflection takes Hᵢ to H₋ᵢ and
Lᵢ to L₋ᵢ₋₁. Together with red reversal it permutes the classes.
A hit to L₂ is impossible since [H₀,L₂] is negative. A hit to L₀
must be negative since [H₀,L₀] is positive. Both claims follow
by sampling H₀ then the low probe and using cyclicity of a red
triangle. A hit to L₁ must be positive by test 1. This checks
every pair of hits at opposite ends.

Now colour each point by the class of **any** of its hits.
If two points of the same colour have hits at a common end,
each can exhibit its assigned colour at that end. For a repeated
signed hit the points cannot have a red edge, by sampling that
column last. For distinct hits at the high end we can rotate
to class zero and apply tests 2 and 3. At the low end reverse
blue, relabelling Hᵢ as Lᵢ and Lᵢ as Hᵢ₊₁. This preserves the
oriented cycle and takes class i to class i+2.

By [noProperThree](../../Four.lean) a monochromatic red edge must
exist, so its endpoints have hits at disjoint ends. The
[structure theorem](hexextra.md) uses such an edge to determine
the whole mixed graph. The [final profile argument](hexfinish.md)
then excludes that graph.

## Details of the tests

Use the [sampling rules](../parallel/turns.md) without overlap.
The first six columns numbered from zero are the highs then the
lows, each in subscript order. Append separators for the six
contacts in this order.

    (0,3) (0,5) (1,4) (1,3) (2,5) (2,4)

Use both joint blue sides at each separator, as in the
[orientation test](hexagon.md). For each such side require
ordinary witnesses receiving all four pairs of red signs from
its endpoints. Each witness is taken separately with the sampled
endpoints having their generic rows on every column. There are
48 witness rows in all.

Fix the ordinary points x and, in tests 2 and 3, y of the
configuration being excluded. Append the following choices of
target probes at these points, each immediately followed by a
middle. Write H or L for the end and + or − for the sign
from the point to its target.

| Test | Choices at x | Choices at y |
|---|---|---|
| 0 | H+, H−, L+, L− | |
| 1 | H−, L+ | |
| 2 and 3 | H−, L+, L− | H+, L+, L− |

For each choice at p, take a target probe on the specified signed
neighbourhood of p by [extreme points](../../Returns.lean).
Sample q from it, choosing t with q < t < p at a high target
and p < t < q at a low target. The marginal of t is free because
a fixed t is impossible in the comparison with q. It reaches
neither end by [extreme order](../../Extremes.lean) and the
comparison with p. Use the ordered labels from p to both new
columns and the joint blue side on q,t. In particular, if j
is the target and w the middle, the blue comparison from w to
j has label minus the end of j, with high coded 2 and low −2.

In tests 2 and 3 add conditional companions to each of the six
targets, at the opposite end with both signs. Append each companion
and its return middle in order. Apply the joint red comparison
and both joint blue sides as in the orientation test. By
reciprocity the companion and parent must hit one another. Require
agreement about red contact in both orders on all opposite-end
pairs. Apply the [sign rule](repeated.md#signs-at-a-middle) at
all the middles, including the fixed-point choices, for ordered
and conditional targets.

All rows use ordered triangles with any two columns. The final
one or two rows are the fixed points. Tests 2 and 3 take the
edge from x to y positive and negative respectively and check
triangles with every column sampled last.

Run `python3 -B nohex.py` here with standard Python. The
[checker](nohex.py) reconstructs the clauses and verifies the
[certificate](nohex.json.gz) by
[unit propagation](../matching/octahedron.py). The counts give
the test, generated clauses, retained clauses and deductions.

    0 252245 1941 1370
    1 155063 3087 2045
    2 1980543 10733 8132
    3 1980543 12872 9585
