# Finding the positions for 783

The input uses the same network game and board encoding as
[the search for 771](../ra771/SEARCH.md). In each line of `positions.txt`
the labels above the diagonal appear in column order 01, 02, 12, 03,
13, 23, and so on. The labels are 1 for a, 2 for b, 3 for the arrow
and 4 for its converse.

Enumerating the triangle-consistent complete boards up to vertex
permutation gives counts of 3, 13, 127, 2,666,
125,156 and 11,719,551 for sizes two through seven. For the largest size
the search also identifies boards that differ only by simultaneous
arrow reversal, leaving 5,874,922 representatives. Reversed exclusions
are recorded explicitly so that the proof generator checks each one.

First play to a fixed point with at most six old vertices and one new
witness. This removes one board of size five and 137 of size six.
Next play eight rounds with up to seven old vertices. Each round
processes the sizes in descending order. Skip
boards containing earlier exclusions. For each remaining board try all
legal labels from its vertices to the witness. Drop rows creating a
copy of an earlier exclusion. Record a new exclusion if some allowed
pair of labels on two endpoints has neither an old witness nor a
surviving row. Make the results available after each size.

| Round | Seven vertices | Six | Five | Four |
|---:|---:|---:|---:|---:|
| 1 | 26,479 | 134 | 0 | 0 |
| 2 | 56,677 | 124 | 0 | 0 |
| 3 | 47,111 | 130 | 0 | 0 |
| 4 | 78,838 | 558 | 4 | 0 |
| 5 | 80,361 | 349 | 0 | 0 |
| 6 | 125,141 | 882 | 11 | 0 |
| 7 | 256,195 | 2,181 | 21 | 0 |
| 8 | 425,701 | 4,370 | 46 | 1 |

The first four-vertex exclusion is the b four-cycle with both diagonals
labelled a. Its code in the search is `122221`.

Keep the exclusions on at most six vertices and return to that board
limit. Thirteen more rounds suffice to exclude every edge.

Combine the three stages in dependency order. Starting at the
single a-edge, recursively trace an obstruction for every reply to
a failing demand. Prefer short reply lists, smaller obstructions and
reuses of already visited positions. This first extraction gave
50,579 positions. Recompute the demands on these positions with
the shared generator and again keep just those reachable from the
last edge. The resulting 26,451 lines are hints. The generator
finds a winning demand for each line and checks 235,805 legal
replies before reduction to Lean lemmas.
