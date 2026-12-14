# Finding the positions for 362

A representation would contain a pair of points joined by a. Such
a pair requires a third point joined to its ends by a and b. In turn
a b-edge requires a b-triangle. The last three lines of
[the input](positions.txt) rule out the triangle, the b-edge and the
a-edge in that order. A key earlier exclusion is the four-point
b-clique, encoded as `222222`.

## Discovery

Use the [network game for 771](../ra771/SEARCH.md) with the table for
362. Only vertex permutations preserve the colours used in the search.
Each board is a complete labelled graph. A demand specifies the two
labels from the endpoints of an edge to a required witness. A reply
can be an old witness or a row of labels to a new point. Discard rows
that violate the triangle table or create a copy of an earlier
exclusion. A demand without a reply excludes the board.

The numbers of triangle-consistent boards up to permutation on two
through seven vertices are 3, 14, 128, 2,408, 98,909 and 8,784,766.
Iterating the exclusion test with up to six old vertices first removed
14 six-point boards. Raising the limit to seven old vertices and
iterating again gave a cumulative total of 26 six-point exclusions
and 7,368 seven-point exclusions.

For the next step allow a ninth point. To seed the search, test a
sample of eight-point boards obtained by extending seven-point boards.
For each vertex sort by the counts of outgoing labels 4, 3, 2, 1 in
that priority, in increasing lexicographic order. Break ties by taking
the least base-four code, with the label minus one at edge 01 as the
least significant digit, followed by 02, 12, 03, 13, 23 and so on.
Sort the seven-point codes numerically. Use indices 0 through 23
modulo 100, starting at zero. Append an eighth point in all legal ways
for which its count vector is at least that of every other point on
the enlarged board. This gave 247,952 distinct new exclusions.

Then revisit seven-point boards. For an unpaid demand with at most
three remaining rows, test the resulting eight-point boards directly
against all demands, allowing a ninth vertex. Stop testing a demand
as soon as a reply survives. Record the new eight-point exclusions
and any seven-point boards left without a reply. Follow each pass
with the ordinary test on smaller boards in descending order. After
the first pass, revisit seven-point boards affected by new exclusions
on seven or fewer points. This selective search sufficed to obtain
the following counts of new exclusions.

| Pass | Eight points | Seven | Six | Five | Four |
|---|---:|---:|---:|---:|---:|
| 1 | 35,771 | 3,788 | 10 | 0 | 0 |
| 2 | 52,279 | 7,919 | 28 | 0 | 0 |
| 3 | 115,179 | 17,035 | 93 | 0 | 0 |
| 4 | 384,923 | 90,391 | 1,064 | 19 | 1 |

Keep the exclusions on up to six vertices and make one further pass
over boards of these sizes. It excludes 1,872 six-point boards, 63
five-point boards, five four-point boards, two triangles and two
single edges. Append the exclusion of the a-edge.

## Replay

Trace dependencies backwards from the final a-edge, using the
[demand selection and projection index](../network/positions.rs) on
the earlier boards in each case. Keep the reachable boards in their
original order. Each of the 24,985 lines gives the labels in the
column order above, using 1 for a, 2 for b, 3 for the arrow and 4 for
its converse. Of these lines 13,170 have eight vertices.

Run `certgen ra362 .` from the repository root. The generator checks
122,780 legal rows, reduces the proof to 10,111 lemmas and compares
the generated files with the Lean sources. The bound of nine points
applies to an individual move. The argument applies to representations
on bases of any cardinality.
