# Finding the positions for 1048

The input lists are hints for a finite network game. Each line gives the
labels above the diagonal of a complete finite board in column order
01, 02, 12, 03, 13, 23, and so on. The labels are 1 for a, 2 for b,
3 for the directed atom and 4 for its converse. The multiplication
table is in `ordinary.rs`. Only permutations of vertices are used.
Reversing all arrows is not a symmetry of this algebra.

The lists contain no moves or replies. The generator starts at a single
edge of label 1 and reconstructs the required part of the proof by
visiting earlier positions. Each emitted move accounts for every legal
reply, up to a change of vertex names in a previous obstruction.

## Ordinary search

To rediscover the lists, enumerate all triangle-consistent boards on up
to seven vertices up to permutation. One can extend representatives of
the previous size with a single vertex in every possible way. For a
cheap isomorphism check sort by the vector of four out-degrees and
permute only within tied groups. The counts for sizes two through seven
are 3, 13, 115, 1,928, 65,180 and 4,085,237.

An exclusion pass over a size ignores boards already containing an
excluded subboard. For each remaining board, list all possible rows
of labels from its vertices to a new vertex, checking every triangle.
Delete any row for which the extension contains an earlier exclusion.
For every pair of vertices i,j with label h, and each pair of diversity
labels a,b with h in a composed with the converse of b, ask for a
vertex w with labels a,b from i,j. An old vertex or one of the
remaining rows can supply it. If some such request fails, record
the board as excluded at the end of the pass. Proceed in descending
order of size, making each completed pass available to the smaller
sizes. Repeat until a round changes nothing or an edge is excluded.

The first search stabilized the levels through size six before adding
size seven. Across both stages the exclusions were 58 boards on six
vertices and 7,357 on seven. They give `initial.txt`.

## Choosing anchors

A trial ordinary search forced one of two six-point patterns. Both have
a directed four-cycle with b diagonals, a point x sending arrows to all
four vertices, and a point y with x → y. Either y also sends arrows to
all four or y receives arrows from all four. The trial assumed both
patterns absent and reached an excluded edge in the ordinary game.
This observation guided the search. It is not needed in the proof.

Over either six-point pattern consider three requests on x,y. In order
their pairs of labels from x,y are (2,3), (3,2), and (3,z), where z
is the label from a cycle vertex to y. These requests have respectively
two, two, and three possible rows. Realizing each pair of requests in
turn gives sixty eight-vertex anchors over the two patterns together.

For each anchor a profile is a row to a ninth point. Keep the possible
labels between distinct points of each pair of profiles. The profiles
themselves may be equal. Remove pairs forbidden by triangles or by a
copy of an initial exclusion involving both exterior vertices. Then
use failure of a witness request to remove more
pairs and profiles until stable. A request on a ten-point board can
use an old vertex or a profile whose links to both exterior points
are still available.

Every embedding of either six-point pattern in that board admits
another view. Start each cycle at its least numbered vertex. For each
of the three pairs of requests use any existing
witnesses and supply fresh ones where needed. The four remaining
vertices must simultaneously be compatible with the new anchor. Test
all assignments of their two additional labels, allowing equality to
a chosen anchor where applicable. Reject the original board if it fails
this test. All views use the same snapshot of the previous local results.
Repeat the local and transfer passes until stable. The generator records
the times of deletions so that their reasons can be reconstructed as
ordinary moves. At most two successive fresh witnesses are needed to
change anchor, so the largest reply has twelve vertices.

## Returning to the ordinary game

At stabilization no anchor remains over the six-point pattern with
two common sources. Over the pattern with a common source and a common
sink, project every surviving profile and both anchor witnesses back
to the first six points. A seven-point extension must occur in each
of the three families of projections. This removes 58 of the 316
possible rows. Add the excluded two-source board and the 58 extensions
to the initial exclusions, then restart ordinary passes over all sizes
through seven. Starting at round 2 for the first full pass, this search
excluded all three edge types in round 37.

Extracting a proof of the a-edge contradiction used eight of these
projected exclusions. They give `projected.txt`. The 13,140 positions
selected from the final ordinary search give `conclusion.txt`. Replaying
the smaller lists can choose another winning move at the same board.
Representatives and the choice of low-branching moves can affect
which hints are retained. The checked proof depends only on the
reconstructed moves and their actual dependencies.
