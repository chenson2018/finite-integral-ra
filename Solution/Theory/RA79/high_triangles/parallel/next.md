# Separation at every negative companion

Suppose H is high, L is low, their ordered comparisons are red
and they have no separator. Orient the ends and name the red
signs as in the [transfer theorem](../rectangle/transfer.md).
For a return middle W the chosen orientation gives

    [H,L] = +,    [L,H] = −,    [H,W] = −,    [L,W] = >.

Let N be **any** negative conditional low companion of H.
Then **H,N are separated**, with

    [H,N] = −,    [N,H] = +,    [L,N] = +,    [N,L] = −.

Consequently H,N admit a rectangle of constant negative sign.
Indeed separation gives a [red rectangle](../rectangle/README.md).
Every joint red comparison from H to N is negative by sampling L
last. To get the constant rectangle, shrink the two sets to exclude
positive comparisons. Otherwise the product filter together with
positive comparisons would extend to a coupling on positive pairs.

## Proof

The comparisons to and from L follow from transfer. We have
[H,N] = − by the [ordinary witness argument](blue.md). Once
separation is proved, [N,H] is red and must be + by sampling
N,H,L in that order.

Suppose H,N have no separator. Take a negative conditional high
companion J of N and a positive conditional high companion P of L.
Write V,T,S for the return middles on the conditional contacts
H,N and J,N and P,L respectively. The second conclusion of
transfer gives

    [J,T] = <,    [N,T] = >,    [J,L] = >,    [L,J] = <.

We have two more exclusions by the
[parallel companion theorem](../rectangle/parallel_target.md).

* The two ordered comparisons between P and L cannot both be −.
  Otherwise [L,H] = − would force separation of H,L.
* The three entries [N,H], [N,J], [J,N] cannot all be +.
  Otherwise H,N would be separated.

There are two ways to contradict these requirements. The Lean proof
uses one extra choice of a low probe G in each of two cases. The
older profile calculation is given below for comparison.

## Direct choice of a companion

If [H,J] differs from <, choose G as a negative conditional low
companion of W. If [H,J] = <, sample H then J and take a witness R
with a positive edge from H and a negative edge from J. Choose G
as a negative conditional low companion of R. In both cases the
joint negative edge constrains the row of G. In particular, wherever
the parent has a negative mark at a bounded middle, G has mark <.
In the second case we also retain the row of R against H,L,W,N,V,J,T.

Use the sampling constraints below with this choice of G. Each
case is inconsistent on its own, so no enumeration of the possible
seven by seven matrices is required. See [NextOther.lean](../../NextOther.lean),
[NextBlue.lean](../../NextBlue.lean) and the [generator](../lean/next_direct.py).

## Bounding the possible end profiles

Fix the probes chosen above. For any ordinary point or probe X
use its row of seven labels to H,L,W,N,V,J,T, always taking X
first. The rows of the seven probes themselves give a seven by
seven matrix M. Each row of M occurs at an ordinary point by
finite intersection. For an arbitrary high or low probe G, we
first bound the possibilities for **M together with the row of G**.
Thus for a given M we will have a list of possible rows for each
end. All choices through T are held fixed as G varies. The
additional choices in each test may depend on G.

Use the [sampling rules](turns.md) with overlap on probe rows.
The first ten columns starting from zero are

    H  L  W  N  V  J  T  P  S  G.

The first return H,W,L has positive joint sign from H to L.
Indeed [H,N] = − and [L,N] = + exclude the other sign by taking
N last. Append seven conditional companions at the opposite end
from their parent, each followed by its return middle. The parent
indices and signs from the parent, in order, are

    (3,+) (5,+) (5,−) (7,+) (7,−) (9,+) (9,−).

Impose the displayed comparisons, both exclusions above, and the
absence of any column separating H from L or H from N.

On the joint blue side W < L take ordinary samples w < y with
their generic rows on all 24 columns. At y retain the actual
positive high target U used to form P. We may require

    [U,D] = [P,D] for all 24 columns D.

Indeed for each D the ordinary set of points carrying that label
to D belongs to P. By definition of the conditional marginal this
set belongs to the target at generic y from L. These finitely many
conditions only restrict the L marginal, so they are compatible
with the coupled choice of w,y.

Append U at index 24. We have [y,U] = +. Check w < y against
all columns, including U. The label from w to U need not equal
[W,U]. For each of the four pairs of red signs take an ordinary
witness receiving them from y,w respectively. Check both edges
to the witness against every column. Also take ordinary witnesses
for all four red sign pairs on each coupled blue side of the
first four returns, independently of w,y. These additional sides
may be sampled with their generic labels to all 25 probes since
U has already been fixed.

## Eliminating ordinary profiles

For each matrix M listed at both ends, form the set of possible
ordinary rows X. A blue label to a high probe is < and to a low
probe is >. Test the triangle formed by X before any ordered pair
of the seven probes, including a repeated probe. Also test X before
each of the following joint comparisons.

    H < W,   W < L,   H < V,   V < N,   J < T,   T < N,   J → N.

The arrow denotes positive red. Use the
[return-sign rule](../alignment/README.md) at W,V,T. If X has
the same red sign to one of these middles and to a listed end
probe, that probe must have mark > at the middle if high or
mark < if low.

For each label d allow an ordinary edge from row X to row Y
only if every triangle formed by sampling a column last is legal.
Repeat the following deletions until stable.

* Every X must still have its prescribed label to the corresponding
  row of M for each of the seven columns. Also, for each end and
  each red sign d, X must have a d-edge to some remaining row in
  that end's list, satisfying the same return-sign rule at W,V,T.
  Indeed an actual point has such targets by the
  [signed threshold lemma](../../TailIteration.lean), and a target
  probe realizes its row by ordinary samples.
* Discard edges with a deleted endpoint. For an edge from X to Y
  of label d, and each legal triangle requiring labels a,b from
  X,Y to a witness, require the a-neighbours of X to meet the
  b-neighbours of Y. Delete failures and their converses.

Require that every row of M survives and that all ordered and
listed joint comparisons between the seven probes still occur
as ordinary edges between those rows. For each comparison we can
sample its endpoints with their generic rows simultaneously.
All matrices fail.

## Verification

Run `python3 -B next.py` in this directory with standard Python.
The [checker](next.py) verifies the [certificate](next.json.gz)
and runs the profile elimination. It prints

    2 439563 276 960
    -2 439563 383 1050
    24 0

For each end (+2 high, −2 low) the first stage reconstructs the
clauses and forbids each listed projection of the matrix and
end row. The projection strings give the 49 row-major entries
of M and then the seven labels of G. A conflict verified by
[reverse unit propagation](../matching/octahedron.py) proves
that these lists suffice. The three counts after each end give
the original clauses, listed projections and checked deductions.
The last line counts the matrices listed at both ends and those
still unresolved.
