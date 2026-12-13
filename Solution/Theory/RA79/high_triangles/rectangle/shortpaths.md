# Excluding a path together with at most one isolated edge

In the [reduced mixed graph](blocks.md), a five- or six-vertex
path cannot be the whole graph, nor can the whole graph consist
of this path and one isolated edge.

## Probe classes

Number the path vertices in order starting at zero. Exchange
ends if needed so the even vertices are high. Number the
additional high and low vertices last if present.

By [the leaf lemma](leaves.md) and possibly reversing red, every
comparison from class 2 to class 1 is positive, and from class 2
to class 3 negative. Also every ordered comparison from 1 to 3 is
positive by the degree-two conclusion there. In the six-vertex
case, apply the lemma at the other end of the path. All comparisons
from 4 to 3 are positive and every ordered comparison from 4 to 2
is negative. These are the triples in `fixed`, in order source,
target and sign.

Call the two edges at the leaves and the possible isolated edge
the **outer edges**. At each take one fixed separator, marked <
by every high probe and > by every low probe in its two classes.
No ordinary point hits both classes of such an edge. These facts
follow from [the degree-two argument](leaves.md) and
[the complete component argument](complete.md).

## Rows and marks

A row records for each class i the nonempty set of labels to
probes in that class from a fixed ordinary point x, together
with the labels from x to the fixed separators. Each label set
is a subset of the two red signs and the blue label of that end.
The signed target theorem in [Returns.lean](../../Returns.lean)
requires both signs at each end. For an entry (i,j,d) of `fixed`,
if x hits both i and j then the only possible red signs are d
to i and −d to j. Indeed take the two probes with the hits
and sample them in order after x.

For any fixed separator with high and low endpoint classes h,l
use the following necessary conditions.

* Mark > implies a hit on every probe of h by sampling that
  probe and then the separator after x. Mark < similarly implies
  a hit on every probe of l.
* For a red mark d, every target of x in sign d must see the
  separator by the blue label opposite to the target's end,
  by the [sign rule](repeated.md#signs-at-a-middle). Thus each
  such high target hits the high endpoint and each such low
  target hits the low endpoint. Their respective partner sets
  must be incomparable by [independence](blocks.md).

For a remaining edge h,l use the second condition whenever x
can miss a probe of h and a probe of l. Indeed take a separator
of these particular two probes by [reciprocity](reciprocity.md).
Its mark must be red. Only the existence of a suitable sign is
required at this edge.

## Comparisons

For two rows x,y and a possible label d between their ordinary
points, impose the triangle rule with each separator taken last.
Also check the label sets s,t of x,y at every common class.
Each a in s requires some b in t making a legal triangle with d,
since one can take the corresponding probe last. Conversely
each b in t requires some a in s.

The function `generic` tests necessary properties of an ordinary
sample from a probe in class k. At the other end it hits precisely
all probes of the partner classes, by the
[finite table](reciprocity.md). On its own end it misses every
probe in every class with a comparable partner set, including
its own, by [independence](blocks.md). In each case the conclusion
holds on a set in the probe since the entire class pair has the
stated ordinary labels beyond finite tests.

Use the following deletions to a fixed point.

* For every label d of x at class k, require a possible comparison
  of label d to a generic row there. Take the probe realizing the
  label and sample it with all the required generic properties.
  For red d, the row must have the forced mark at each fixed
  separator where x has mark d.
* For every surviving comparison require a witness for each legal
  pair of diversity labels in the two remaining positions of a
  triangle. Both comparisons to the witness must still be present.

These rules preserve every realized row and comparison. All
rows are deleted.

## Reproduction

Run `python3 -B shortpaths.py` in this directory with the standard
library. The [checker](shortpaths.py) gives the number of path
vertices, the number of isolated edges and the successive row
counts.

    5 0 [0]
    5 1 [126, 126, 0]
    6 0 [5, 0]
    6 1 [828, 768, 357, 107, 32, 24, 2, 0]
