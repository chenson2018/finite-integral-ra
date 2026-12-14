# Finding the positions for 1248

The input uses the same network game and board encoding as
[the search for 771](../ra771/SEARCH.md). In each line of `positions.txt`
the labels above the diagonal appear in column order 01, 02, 12, 03,
13, 23, and so on. The labels are 1 for a, 2 for b, 3 for the arrow
and 4 for its converse.

Enumerating the triangle-consistent complete boards up to vertex
permutation gives counts of 3, 12, 117, 2,227,
87,451 and 6,319,250 for sizes two through seven.
The search uses only vertex permutations and retains all arrow orientations.

First play to a fixed point with at most six old vertices and one new
witness. Three rounds remove 49, 5 and 2 six-vertex boards respectively.
Next play 19 rounds with up to seven old
vertices. Each round processes the sizes in descending order. Skip
boards containing earlier exclusions. For each remaining board try all
legal labels from its vertices to the witness. Drop rows creating a
copy of an earlier exclusion. Record a new exclusion if some allowed
pair of labels on two endpoints has neither an old witness nor a
surviving row. Make the results available after each size.

| Round | Seven vertices | Six | Five | Four |
|---:|---:|---:|---:|---:|
| 1 | 7,907 | 20 | 0 | 0 |
| 2 | 7,676 | 25 | 0 | 0 |
| 3 | 7,384 | 16 | 0 | 0 |
| 4 | 6,059 | 30 | 0 | 0 |
| 5 | 6,826 | 30 | 0 | 0 |
| 6 | 10,464 | 35 | 0 | 0 |
| 7 | 10,189 | 54 | 0 | 0 |
| 8 | 19,715 | 187 | 1 | 0 |
| 9 | 7,816 | 35 | 0 | 0 |
| 10 | 10,502 | 46 | 0 | 0 |
| 11 | 18,478 | 203 | 1 | 0 |
| 12 | 14,707 | 71 | 0 | 0 |
| 13 | 27,079 | 166 | 1 | 0 |
| 14 | 53,219 | 328 | 1 | 0 |
| 15 | 83,461 | 643 | 5 | 0 |
| 16 | 150,269 | 1,144 | 5 | 0 |
| 17 | 190,661 | 2,017 | 21 | 1 |
| 18 | 210,762 | 2,657 | 34 | 1 |
| 19 | 193,976 | 2,503 | 23 | 0 |

The first four-vertex exclusion is `113311`, a four-cycle of a-edges with
arrows along both diagonals. The next is `113422`.

Keep the exclusions on at most six vertices and return to that board
limit. Four more rounds suffice to exclude every edge.

Combine the three stages in dependency order. Starting at the
single a-edge, recursively trace an obstruction for every reply to
a failing demand. Prefer short reply lists, smaller obstructions and
reuses of already visited positions. This first extraction gave
26,191 positions. Recompute the demands on these positions with
the shared generator and again keep just those reachable from the
last edge. The resulting 9,624 lines are hints. The generator
finds a winning demand for each line and checks 68,008 legal
replies before reduction to Lean lemmas.
