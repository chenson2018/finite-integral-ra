# At most 23 distinct crossing neighbourhoods at either end

In a nonempty representation of 79₈₃ let B be the zero-one matrix
between high probes and low probes, with a one for a red crossing.
By [reciprocity](../rectangle/reciprocity.md) either sampling order
gives the same matrix and every joint red edge gives a one. A
neighbourhood means the support of a row or column of B.

Call a family of high probes independent here if every ordered
comparison between them is blue. We prove the following bounds,
also valid with the ends exchanged.

* On an independent high family, B has **rank at most three over
  the field of two elements**. It has at most **five distinct rows**
  there, or at most **three** if they have a common low neighbour.
* Every low probe has neighbours of at most **six** distinct row
  types.
* In total B has at most **23 distinct rows** and at most **23
  distinct columns**.

The last two bounds apply to the table after identifying equal
neighbourhoods. Neither the rank test nor its consequences need an
assumption that the probe spaces are finite.

## Deductions from the independent family bounds

For any fixed free probe D, the high probes sending a given red sign
to D form an independent family. A red comparison within it would
give an illegal red triangle by taking D last. Thus splitting the
neighbours of a fixed low probe by the sign they send it gives at most
twice three distinct rows.

Choose a high H and a low partner L by [pairing](../rectangle/paired.md).
Choose a separator W with [H,W] = < and [L,W] = >. Partition the high
probes by their marks at W. The two red marks give at most five rows
each. Write X for those marked < and Y for those marked >. Every
probe in X hits L and every probe in Y hits each member of X, by
the blue triangle rule with W last. In the latter assertion the
probe in Y is taken first.

If X is independent it has at most three rows, since it has common
neighbour L. The probes in Y hit H, giving at most ten rows by
splitting by sign. Otherwise X has at most six rows, and Y is
independent. Indeed a fixed ordered red comparison in X forces
every probe in Y to send the same sign to its first endpoint.
Thus the totals are at most 10 + 3 + 10 and 10 + 6 + 5 respectively.

## The rank and row tests

It suffices to work on finite independent high families. Any failure
of the bounds on the number of rows has a finite witness. A fourth
independent column would likewise be witnessed on finitely many
rows, by taking a row detecting each nonzero binary combination
of the four columns.

Consider a square submatrix on independent high probes and arbitrary
low probes. Call it reduced if its rows are nonzero and distinct
and so are its columns. For each reduced three by three matrix we
bound the possible ordered labels between its low probes. A string
lists those six labels in lexicographic order of the ordered pairs
of distinct low indices. The following numbers count the strings in
the verified lists. The rows are written in order, with row and
column permutations allowed.

| Matrix | Strings |
|---|---:|
| 001/010/100 | 108 |
| 001/010/101 | 64 |
| 001/010/111 | 0 |
| 001/011/101 | 20 |
| 001/011/110 | 22 |
| 001/011/111 | 2 |
| 011/101/110 | 0 |
| 011/101/111 | 0 |

If the rank exceeds three, there is an invertible four by four
submatrix. The checker enumerates all 51 such matrices up to row
and column permutations. On each triple of columns intersect the
lists from all reduced three by three submatrices on those columns,
accounting for the column permutations. The lists must allow a
simultaneous choice of ordered labels on all shared pairs. Only
six matrices pass this test. Each is excluded by the sampling test
below. This proves the rank bound.

Take a basis of the columns restricted to the finite family. The
entries on that basis distinguish the rows. All rows are nonzero by
[pairing](../rectangle/paired.md). If the rank is below three,
there are at most three distinct rows. Otherwise six distinct rows
would give six different nonzero binary words of length three.
The checker tests all seven such subsets and finds none compatible
with the three by three lists.

If there is a common neighbour, include its all-ones column first in
the basis of a nonempty family. At rank three, four distinct rows
would require the words 100, 101, 110 and 111. The last three give
the forbidden matrix 011/101/111 after permuting columns. This proves
the stronger row bound.

## Sampling test and verification

For a matrix of order n, number the high probes first, then the
low probes, starting at zero. For each one in row-major order append
a separator, marked < at its high endpoint and > at its low endpoint.
It gives a mixed return by sampling it after the endpoints. Zero in
the sign field of a return in the checker skips the joint red sign
and uses both coupled blue sides. For each such side take ordinary
witnesses receiving each of the four possible pairs of red signs.
Each witness uses its own samples of the two endpoints with their
generic labels to all the columns.

At each of the initial 2n probes, in order, take opposite-end
conditional companions in signs + and −, each followed by the
middle of its return. Use the [sampling rules](turns.md) without
overlap. Impose blue comparisons in both orders between the initial
high probes. Require all mixed comparisons, including those involving
the companions, to agree in redness with their reverse comparisons.
Each conditional comparison gives a joint red pair, hence is red
in both orders by reciprocity. When the ordered sign from the parent
disagrees with its conditional sign, both red signs occur jointly,
so its return separates by the [local return theorem](local.md).

For n = 3 forbid every listed string in turn by adding a clause
excluding that assignment. Conflict proves the list covers every
possible string. For n = 4 use the allowed strings on every tested
triple of low probes. A fresh variable for each option implies its
six entries, and some option must hold. Fix the first one in the
matrix to have positive sign from high to low by red reversal. The
lists for triples were proved without any sign normalization, so
remain applicable after this choice.

Run `python3 -B traces.py` in this directory with standard Python.
The [checker](traces.py) regenerates clauses, keeps the indicated
subset in each test, and verifies the [certificate](traces.json.gz)
by [reverse unit propagation](../matching/octahedron.py). It prints
the matrix, generated clauses, selected clauses and checked deductions
for all eight triple tests and six tests of order four, then
`Rank four 51 6`.
