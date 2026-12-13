# Comparisons on three different cyclic colours

Suppose the red graph on some high region admits a cyclic
three-colouring. This means that every positive red arrow goes
from colour i to i+1 modulo three. This hypothesis arises, for
example, from [silence at both ends](../rectangle/dual.md).
It colours every high probe by the class belonging to it.
Every joint positive comparison between high probes increases
the colour by one, by taking the colour classes in the two marginals.

Write X hits Y when the comparison sampled from X and then Y is
red. Either red sign counts. Take three high probes of distinct
colours.

1. If X and Y miss each other, then either **all six ordered
   comparisons are blue**, or the third probe hits both X and Y.
2. If X hits both Y and Z and there is any joint red contact between
   Y and Z, at least one of Y,Z hits X.
3. If all six comparisons are blue, there is at most one unordered
   pair with joint red contact.

These rules apply with either choice of high end.

## Consequences

In particular, in an [ordered triangle](../ordered_triangle.md)
the first probe receives a hit from at least one of the other two.
Thus at least one pair in the triangle has red comparisons
in both orders.

The first two rules alone leave at most **31 of 64** patterns of
ordered hits on the three colours. With a mutually missing pair
there is the empty pattern, or a choice of the third probe which
must hit both, with both reverse entries free. This gives at most
1 + 3 × 4. Otherwise each of the three unordered pairs has three
possibilities. From these 27 patterns exclude the nine with one
probe hitting both others and receiving neither hit. For each of
the three choices of that probe, there are three ways to compare
the other two. No pattern is excluded twice.

## Finite tests

The [checker](triples.py) labels the initial probes 0,1,2 by
their colours. Rotate colour names and if necessary reverse red
and negate all colours. Thus any ordering of the three probes
can be used for this normalization.

* In `from` and `to`, probes 0 and 1 miss each other and 2 misses
  1. The tests deny respectively that 0 can hit 2 or that 2 can hit
  0. If 1 hit 2, apply the same reasoning to the mutually missing
  pair 0,2 with third probe 1 missing 0. This gives rule 1.
* In `fork`, probe 0 hits both others and neither hits it. Impose
  a joint positive comparison from 1 to 2.
* In `path`, all six ordered comparisons are blue. Impose separate
  joint positive comparisons from 0 to 1 and 1 to 2. Any two joint
  red contacts on distinct pairs can be named this way.

Each tuple (i,d,b) in `cases` followed by `extra` appends a
conditional companion of i with sign d on end b, where 2 is high
and −2 low. For opposite ends append its return middle immediately
afterwards. Use the [sampling and overlap rules](../alignment/crossing.md)
as implemented by [sampling](../parallel/turns.py). The same-end
companions are high. Their colours follow from the joint signs,
and the checker imposes the joint triangles before and after
each of those pairs. All other high colours are variables.
Only comparisons between high probes are subject to the cyclic
colour rule. No ordinary witness rows are required.

Run `python3 -B triples.py` using standard Python. The
[certificate](triples.json.gz) provides clause selections and hints,
checked by [unit propagation](../matching/octahedron.py) through
a final contradiction. The counts of generated, selected and
additional clauses are

    from 179954 838 421
    to 137104 617 318
    fork 8360 55 37
    path 15934 79 54
