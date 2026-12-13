# The reduced graph is a forest

Take the [crossing graph](../rectangle/reciprocity.md) between high
and low probes. Identify equal neighbourhoods on each side. The
result has **no cycles**. The restriction to this reduced graph is
essential. Several probes in one class can still give a square with
probes in an adjacent class.

The [path tests](paths.md) and [directed cycle exclusions](cycles/README.md)
exclude induced cycles of length at least eight. The
[ordinary profile argument](../rectangle/hexfinish.md) excludes
induced six-cycles. Thus the [component structure](forest.md) applies
everywhere. Suppose a square remains. Write its high vertices C,K
and its low vertices D,L, with C,D of degree three and K,L of degree
two. Let A be the third neighbour of D, and B the third neighbour of C.

Neither A nor B is a leaf. Choose M adjacent to A other than D, and
J adjacent to B other than C. In the order C,K,A,J on the high side
and D,L,B,M on the low side, the resulting matrix must be

    1110
    1100
    1001
    0010

Indeed K,L already have their two neighbours and C,D have their
three. An edge from A to B would make two squares sharing an edge.
An edge from J to M would give a six-cycle. By the component structure
cycles of length greater than four are impossible even with chords.

* If J is a leaf, its neighbourhood is contained in that of C.
  By [independence for comparable neighbourhoods](../rectangle/blocks.md)
  both ordered labels between J and C are blue. Test `leaf` excludes
  this matrix with those two labels.
* Otherwise J has a neighbour T other than B. This is a new vertex,
  and it misses A, since an edge from A to T would give a six-cycle
  through D,C,B,J. Appending T gives the matrix below. Test
  `extension` excludes it without any additional comparisons.

      11100
      11000
      10010
      00101

These tests apply to arbitrary representatives of the indicated
classes. This proves the assertion. In particular the
[description by paths and leaves](forest.md) now holds directly,
without any square deletions. The [single-edge exclusion](../rectangle/isolated.md)
requires at least one component with a longest path on five or
more vertices.

## Verification

Run `python3 -B nosquare.py` here. The [checker](nosquare.py) uses
the [matrix tests](paths.md#finite-verification), normalizing the
ordered label from C to D to positive. In `leaf` the extra units
are the forward blue labels from columns 0 to 3 and 3 to 0, both
high. The [certificate](nosquare.json.gz) uses reverse unit propagation.
The counts after the name are witness rows, generated clauses,
retained clauses and deductions.

    leaf 40 1780443 3650 1559
    extension 50 2654116 5145 2418
