# Partner marks at a parallel pair

Suppose H is high, L low and [H,L] = [L,H] = +, where brackets
sample the left probe first. Let W be any separator of H,L,
so [H,W] = < and [L,W] = >. Let K be any high partner of L.

* We have [K,W] equal to < or +.
* If [K,W] = +, all joint comparisons from K to L are negative.
* In particular **every negative conditional high companion K of
  L has [K,W] = <**. Every negative conditional low companion of H
  has mark > by exchanging ends. Indeed the former has a positive
  joint comparison from K to L, and is a partner by
  [reciprocity](../rectangle/reciprocity.md).

Reversing red gives the corresponding statements at a negative
parallel pair.

## Red rectangles

All mixed joint red pairs have red rectangles by reciprocity.
When two probes X,Y have red rectangles with the same opposite
probe P and X,Y admit a joint red sign, the comparisons of X and Y
with P are each uniformly red of a single sign. To see this,
intersect the two sets in P. In each outer set retain just points
participating in an edge of that sign with the other outer set.
The joint comparison ensures these restrictions belong to X and Y.
Every such ordinary edge makes a red triangle with **every** point
of the intersection, fixing both signs by cyclicity.

Consequently H and K have no joint red comparison, since H,L admit
both joint signs. Dually no low partner of H is jointly red to L.
Let S be any separator of K,L. Then [H,S] = <. Indeed mark > would
force a hit on K. A red mark would send a conditional low companion
of H in that sign to mark < by the
[return-sign rule](../alignment/README.md). This companion is a
partner of H but hits L, also impossible. The hit follows because
a low row with mark < cannot have blue label > to L, by sampling
S last.

The same blue argument at W excludes [K,W] = >. Suppose [K,W]
is red of sign d. Take a conditional low companion N of K in sign
d and a return middle V. Then [N,W] = <, so [N,L] is red. The
red rectangle observation at the common partner K forces

    [K,N] = [N,L] = [L,K] = d,     [N,K] = [K,L] = −d.

In particular the second assertion above holds for d positive.
Choose a separator T of K,N. We now exclude d negative.

## Finite check

The [checker](dualmark.py) first uses the following twelve columns.

    H L W K S N V T Q E J F

For W,S,T sample the endpoints first and the separator last.
Use the returns H,W,L and K,S,L and K,T,N with red signs +,+,−
from high to low respectively. The other joint sign from H to L
is also available. Alongside K,V,N take two more conditional
choices with their return middles.

* At W take a positive low target Q with middle E.
* At H take a negative low target J with middle F.

Each middle is the marginal obtained by sampling the target after
the parent point p and choosing t with p < t < q for the target
sample q. In particular E is free since no fixed ordinary point
can be below a low sample. We impose no bounds at E.

Take x,y,z from H,L,W respectively in that order, with x to y
positive and x < z < y. Keep the actual target and middle at x
used for J,F as columns U,G, then those at z used for Q,E as
columns P,C. Require x,y,z,U,G,P,C to have the rows of H,L,W,J,F,Q,E
on the first twelve columns by the [late sampling argument](../rectangle/hit.md).
Here x to U is negative, z to P positive, and x < G < U and
z < C < P use the fixed points and the joint blue sides.
G,C reach neither end by the
[fixed-parent argument](../rectangle/paired.md).

Use the [sampling rules](turns.md) without overlap. Apply ordered
and conditional mark implications at W,S,V,T,F and ordered mark
implications at G,C. Between all opposite-end columns use
reciprocity. On the fixed positive edge x,y take an ordinary
witness receiving signs −,+. On each of the blue sides L,W and
J,F take witnesses receiving signs +,+ and +,−. Use separate
samples on those sides with the generic rows on the sixteen
columns, and test all witnesses with each column sampled last.

Run `python3 -B dualmark.py` with standard Python. It reconstructs
the clauses and verifies the [certificate](dualmark.json) by
[unit propagation](../matching/octahedron.py). Counts of generated
clauses, retained clauses and further deductions are

    57090 444 313
