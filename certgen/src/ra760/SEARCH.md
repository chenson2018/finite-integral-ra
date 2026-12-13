# Finding the positions for 760

The input uses the same network game and board encoding as
[the search for 771](../ra771/SEARCH.md). In each line of `positions.txt`
the labels above the diagonal appear in column order 01, 02, 12, 03,
13, 23, and so on. The labels are 1 for a, 2 for b, 3 for the arrow
and 4 for its converse.

Enumerating the triangle-consistent complete boards up to vertex
permutation gives counts of 3, 14, 128, 2,437,
102,243 and 9,279,776 for sizes two through seven. For the largest size
the search also identifies boards that differ only by simultaneous
arrow reversal, leaving 4,657,119 representatives. Reversed exclusions
are recorded explicitly so that the proof generator checks each one.

First play to a fixed point with at most six old vertices and one new
witness. This removes 39 six-vertex boards. Next play 20 rounds with up to seven old
vertices. Each round processes the sizes in descending order. Skip
boards containing earlier exclusions. For each remaining board try all
legal labels from its vertices to the witness. Drop rows creating a
copy of an earlier exclusion. Record a new exclusion if some allowed
pair of labels on two endpoints has neither an old witness nor a
surviving row. Make the results available after each size.

| Round | Seven vertices | Six | Five | Four |
|---:|---:|---:|---:|---:|
| 1 | 4,605 | 56 | 0 | 0 |
| 2 | 3,151 | 10 | 0 | 0 |
| 3 | 882 | 8 | 0 | 0 |
| 4 | 495 | 4 | 0 | 0 |
| 5 | 346 | 6 | 0 | 0 |
| 6 | 977 | 6 | 0 | 0 |
| 7 | 240 | 6 | 0 | 0 |
| 8 | 970 | 12 | 0 | 0 |
| 9 | 3,357 | 62 | 2 | 0 |
| 10 | 643 | 18 | 0 | 0 |
| 11 | 2,605 | 66 | 2 | 0 |
| 12 | 1,896 | 40 | 3 | 0 |
| 13 | 4,066 | 35 | 0 | 0 |
| 14 | 4,934 | 70 | 3 | 0 |
| 15 | 9,187 | 142 | 2 | 0 |
| 16 | 93,482 | 258 | 0 | 0 |
| 17 | 76,636 | 250 | 3 | 0 |
| 18 | 95,792 | 598 | 7 | 0 |
| 19 | 148,136 | 1,109 | 11 | 1 |
| 20 | 422,597 | 3,916 | 43 | 0 |

The first five-vertex exclusions involve b-cliques. By the end of
round 19 a four-vertex b-clique itself is excluded.

Keep the exclusions on at most six vertices and return to that board
limit. Three more rounds suffice to exclude every edge.

Combine the three stages in dependency order. Starting at the
single a-edge, recursively trace an obstruction for every reply to
a failing demand. Prefer short reply lists, smaller obstructions and
reuses of already visited positions. This first extraction gave
29,002 positions. Recompute the demands on these positions with
the shared generator and again keep just those reachable from the
last edge. The resulting 17,339 lines are hints. The generator
finds a winning demand for each line and checks 107,161 legal
replies before reduction to Lean lemmas.
