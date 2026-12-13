# Finding the positions for 771

Each line of `positions.txt` gives a complete board in upper-triangular
column order 01, 02, 12, 03, 13, 23, and so on. The labels are 1 for
a, 2 for b, 3 for the directed atom and 4 for its converse. The list
contains 19,075 boards. The generator in [`positions.rs`](../network/positions.rs) finds a winning
demand at each board, using only earlier boards to rule out replies.
The last board is one a-edge.

## Search

Enumerate all triangle-consistent boards on two through seven vertices,
up to vertex permutation. Extend each representative of the previous
size by one vertex in every way permitted by the table. Sort vertices
by the four counts of incident labels directed out of that vertex,
then permute within ties for a canonical code. The numbers of
representatives are 3, 13, 117, 2,141, 84,585 and 6,723,422. At size
seven, simultaneous reversal of all arrows further reduces the search
to 3,371,740 representatives. When a board is excluded add its reverse
as well. The generator checks each orientation separately.

A pass visits all boards of one size that contain no previously
excluded subboard. For each board list the possible rows of labels
from old vertices to a new vertex w. Discard rows that violate a
triangle or make a copy of an earlier exclusion. For each pair x,y
and each pair of diversity labels c,d allowed by the triangle table,
ask for a witness w with xw = c and yw = d. Check both old vertices
and surviving rows. If some demand fails, record the board as excluded
at the end of the pass. Work in descending order of board size each
round. Each completed pass is available to the next one.

First stabilize the levels through six vertices. Two rounds excluded
171 and 8 six-vertex boards. Then run nine more rounds including the
seven-vertex level. The counts of newly excluded boards, including
arrow reversals, were as follows.

| Round | Seven vertices | Six | Five | Four |
|---:|---:|---:|---:|---:|
| 1 | 60,351 | 87 | 0 | 0 |
| 2 | 51,683 | 63 | 0 | 0 |
| 3 | 46,783 | 114 | 0 | 0 |
| 4 | 66,662 | 277 | 1 | 0 |
| 5 | 88,431 | 521 | 3 | 0 |
| 6 | 116,780 | 626 | 2 | 0 |
| 7 | 175,217 | 1,288 | 4 | 0 |
| 8 | 320,340 | 3,784 | 30 | 1 |
| 9 | 839,899 | 11,403 | 145 | 3 |

The first four-vertex exclusion is `133443`, a directed triangle
with one vertex doubled to an a-edge. The others are `113343`,
`113443` and `133441`. Restart the search through size six using
just these four exclusions. After two rounds every edge is excluded.
All stages use at most eight vertices including the new witness.

## Extracting a short list

Combine the three stages in chronological order, keeping only the
first occurrence of each board up to permutation. Start at the
single a-edge. Find a failing demand and recursively visit one
earlier exclusion for each legal reply. Prefer smaller subboards
and previously visited positions. In the discovery run this gave
66,040 boards in dependency order. The order of independent boards
can vary with parallel scheduling.

Run the demand selection in [`positions.rs`](../network/positions.rs) on this shorter list. Each
earlier board is indexed in all ways of setting aside one vertex as
the new witness. Match the remaining vertices against subsets of the
current board. Each match forbids a family of rows, determined by the
labels to the vertex set aside. Prefer the demand with the fewest
legal replies among those with no old witness and all replies covered.
Trace back from the final edge once more and keep just the reachable
positions in their existing order. These are the lines supplied in
`positions.txt`. Repeating the generator on these lines checks 168,070
legal replies before the common reduction to Lean lemmas.
