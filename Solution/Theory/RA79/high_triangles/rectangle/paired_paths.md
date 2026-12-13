# Two paths on five vertices with opposite leaves

We exclude the first two possibilities in the
[two-component list](two_trees.md). Assume that the reduced crossing
graph consists of two paths on five vertices, with both leaves high
on the first path and both low on the second. There may also be one
isolated edge.

Number the first path 0 through 4, the second 5 through 9, and the
optional high and low vertices 10 and 11. Call the ordered label of
a point or a probe to a separator its mark. As usual a target of a
point is an end probe to which it has a red label.

## Fixed signs and marks

The [leaf sign theorem](leaves.md) allows the following normalization.
Reverse red if necessary, and reverse the numbering on the second
path if needed. On each path, using local indices 0 through 4, the
three comparisons

    2 to 1,    3 to 2,    1 to 3

are positive for any representatives, including in joint samples.
In particular this specifies [2,1] and [7,6] as positive in the full
numbering. Call these signs and their reverses the fixed signs.
On the edges incident to leaves no ordinary point can have targets
in both classes, by the [degree-two argument](leaves.md) and
[complete component argument](complete.md).

If an isolated edge is present, take its separator first. For each
path take a separator of the centre and vertex 1, then one of the
centre and vertex 3. We record a path separator by a triple (a,b,c)
of the corresponding leaf, its neighbour and the centre. Write Bᵢ
for the blue comparison to end i, namely < for high and > for low.

At this separator every probe of classes a and b has its own blue
mark Bₐ or Bᵦ respectively, by the [leaf theorem](leaves.md). Probes
of the other neighbour of the centre have mark Bₐ by the same
theorem applied from the other leaf. The chosen representative of
c has mark Bₐ. No other member of c can have mark Bᵦ, since this
would force a hit on that representative. At an isolated edge use
a = 10 and b = 11 with no c. Both classes again have their own
blue marks.

### Comparisons between separators

Only in the case with an isolated edge do we restrict these
comparisons. Use the [two-tree test](two_trees.md) with paths
starting at opposite ends and one appended edge, case `55d1`.
Take the selected probes and separators as in that test, using the
squares on all five outer edges. This selection is possible before
fixing the numbering on the second path, since the sign from 7 to 6
only depends on the classes. The separator indices in order are

    30, 23, 24, 27, 28.

The checker imposes the normalization at 7,6 and excludes the eight
listed matrices in a single test, which gives a conflict. Thus one
of those matrices must occur. Each string in `MATRICES` lists the
off-diagonal entries in lexicographic order of ordered pairs.

We need only check the first two matrices in the profile argument.
Reversing red while reversing the numbering of both paths preserves
the normalization and swaps each pair of path separators. Reversing
blue while exchanging the two paths exchanges the pairs. Both
operations retain the isolated-edge separator. The checker verifies
that these operations on the first two matrices give all eight.
Only the listed properties of the separators are used from this
point on.

## Profiles of ordinary points

A profile records the nonempty set Xᵢ of labels from an ordinary
point x to probes of each class i and the individual marks at the
selected separators. Each Xᵢ is contained in the two red signs and
Bᵢ. Both red signs must occur at each end by
[extreme neighbours](../../Returns.lean). Impose the fixed signs
against arbitrary labels to the corresponding classes by sampling
two probes after x. Also impose the prohibition on targets in
both classes at an outer edge.

The checker uses two further tests.

1. If x can miss probes of both classes at an edge i,j, choose two
   such probes and a separator of them. Its mark at x must be red.
   For the mark d, every target of sign d has blue mark opposite to
   its own end by the [return-sign rule](repeated.md#signs-at-a-middle).
   Thus it hits the chosen endpoint on its side. By
   [independence](blocks.md) its neighbourhood must be incomparable
   with that of that endpoint. Hence we may exclude a profile when
   both signs occur in classes comparable to i or j.
2. At a selected separator (a,b,c) a mark Bₐ forces x to hit all
   of class b. A mark Bᵦ forces hits on all of a and on the chosen
   centre if present. A red mark d precludes targets in sign d
   anywhere in a,b or the centre class if present, by their mark
   restrictions above. When a matrix was selected, check the
   triangles with any two separators sampled after x.

At a generic sample from a probe of class k the label sets to
comparable classes and to opposite-end nonpartners are exactly
their singleton blue labels. For partners there is no blue label.
At a fixed comparison from k the label set is its singleton sign.
Indeed membership in any of the finitely many classes is tested by
an ordinary set. If another label to some probe in a class were
available generically, choose such probes conditionally. Their
marginal still belongs to that class, and the resulting joint
comparison contradicts the specified restriction. Impose also
the marks known throughout class k.

## Deleting comparisons

Use the [ordinary profile comparison test](hexfinish.md#ordinary-comparisons).
It requires every member of each label set to have a compatible
member of the corresponding set at the other endpoint, in both
directions. A mark is treated as a singleton label set.

For every d in Xᵢ there must be an ordinary comparison in label d
from x to a candidate generic profile for class i. Indeed take a
probe giving the label and sample it. For red d its generic marks
must be opposite to Bᵢ at every coordinate where x has mark d.
The checker first removes generic candidates violating this rule
until stable, then removes ordinary profiles violating it.

On the remaining profiles impose the same test with the surviving
comparisons. Delete all comparisons at a failing profile. Also
require a possible ordinary witness for each legal triangle demand
on a surviving comparison, as in the [path calculation](../parallel/short.md).
Both tests preserve every comparison realized by ordinary points.
All comparisons disappear, a contradiction.

## Reproduction

Run `python3 -B paired_paths.py` here with standard Python.
The [checker](paired_paths.py) gives first the counts of witnesses,
generated clauses, retained clauses and deductions checked in the
[certificate](paired_paths.json.gz). The next lines give initial
and reduced profile counts, followed by successive comparison
counts. They cover the paths alone, then with the extra edge and
each of the two representative matrices.

    65 822983 5712 4996
    5298 2474 8651260 1631351 0
    22030 567 589220 682 0
    24638 567 589220 682 0
