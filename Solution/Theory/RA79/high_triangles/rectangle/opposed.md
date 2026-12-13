# Opposite marks at the two low probes

Suppose H is high, L,N are low and

    [H,L] = +,    [L,H] = −,    [H,N] = −,    [N,H] = +,
    [L,N] = +,    [N,L] = −.

Take a mixed return H,W,L with [H,W] = −, [L,W] = >. Suppose
H,L have no separator and T separates H,N. Thus [H,T] = < and
[N,T] = >.

This applies when H,L are oriented as in [transfer](transfer.md)
and a negative conditional low companion N at H is separated from
H. Transfer gives [L,N] = + and [N,L] = −. The
[companion hit](../parallel/blue.md) gives [H,N] = −. Separation
forces a reverse hit, necessarily positive by sampling N,H,L.

**Conclusion.** In column order H,L,W,N,T, the rows of W,T belong
to the following list. The last column gives the possible joint
comparisons from H to L left by the calculation.

    W       T       H to L
    ->>>+   <>-+<   +<>
    ->>>+   <>--<   +<>
    <-<>+   <>-+<   +<>
    <-<>+   <>--<   +<>
    <-<>-   <>++<   +
    <-<>-   <>+-<   +

In particular, [T,H] = <, [T,L] = > and [T,T] = <. The red
comparisons [W,T] and [T,W] have opposite signs. **If [W,T] = −
then H,L have a rectangle of constant positive sign.** Indeed
otherwise coupling on pairs that fail that sign gives a forbidden
joint comparison. Equality of the two samples is excluded by the
opposite end tests. The first four rows also allow the elementary
exclusion of a joint < from high to low by
[extreme order](../../Extremes.lean).

## The two low rows

Sampling T after H,N shows that it too is a mixed return middle.
By the [return-sign rule](../alignment/README.md), [H,W] = −
and [H,N] = − give [N,W] = <. A negative mark of L at T would
force [H,T] = >, and a positive mark would force [N,T] = <.
The mark > would separate H,L, so [L,T] = <.

Thus L,N have opposite blue marks at both middles. In particular
the two low probes themselves carry a constant positive rectangle.
Choose the prescribed marks and signs to H on each side. Sampling
the two middles separately after any such pair excludes both blue
directions. Sampling H last forces the positive sign. Likewise
both ordered comparisons between the middles must be red, by
sampling L and N separately before them.

## Ordinary witnesses

Run `python3 -B opposed.py` here with standard Python. The
[checker](opposed.py) enumerates 42 initial tables and retains
the six rows displayed above. No certificate or solver is needed.

Record each ordinary point by its five labels to H,L,W,N,T.
These are diversity labels and satisfy the end restrictions.
The row of each probe is the record of its generic samples.
Test `fits` imposes legal triangles with any two probes sampled
in order after a point. It also tests the four coupled blue sides
of the returns against a preceding point, and the return-sign rule
at each middle for targets H,L,N. Test `link` imposes legal triangles
on a pair with a prescribed label and each column sampled last.
For the initial tables require blue diagonals, `fits` on the five
rows, and `link` on the four coupled sides.

For each table keep all records passing `fits`. For each diversity
label keep all ordered pairs of records passing `link`.

* For any actual ordinary record x and each probe with generic
  record y, there is a point with record y receiving the prescribed
  label from the point of record x. Thus remove a record if a
  required pair has disappeared.
* For any actual diversity edge, each legal triangle demand is
  realized by an ordinary witness. Remove a pair if an endpoint
  record has disappeared or some demand has no possible third
  record with both required edges.
* Reject the table if a probe row or a coupled blue side disappears.
  Otherwise continue until stable.

No actual record or comparison can be lost by these steps.
In particular any joint comparison occurs on the corresponding
two generic records, which gives the last column of the list.

## Other returns between H and N

Under the same hypotheses, take **any** mixed return H,V,N.
Then [N,V] = > and [L,V] = <. If H,L admit a joint blue
comparison then [H,V] = <, so **every** such V separates H,N.

Indeed [H,V] is < or + and [N,V] is > or − by the diagonal and
return-sign rules. The mark of L cannot be red, by its signs to
H and N. If H is marked <, the absence of separation of H,L forces
[L,V] = <. If H is marked +, the positive hit on L gives the same
conclusion by the return-sign rule.

If [H,V] = < and [N,V] = > there is nothing more to prove.
For the other three combinations run `python3 -B opposed_extra.py`
in the same directory. The [extension check](opposed_extra.py)
appends V to each of the six matrices. It uses the same ordinary
witness test, now including both coupled blue sides and the
return-sign rule at V. The last column in the output again gives
the possible comparisons from H to L. The eight surviving tables
have two properties.

* Only + is left from H to L.
* [V,W] = +.

Finally [N,V] = − and [V,W] = + together are impossible. The
calculation at the start of the same checker uses
[the sampling rules](../parallel/turns.md) on H,L,W,N,T,V,K,D
in that order. K is a negative conditional high companion of N
with return middle D. The returns through W,T,V use the original
two blue sides of each. Their specified red signs also occur in
ordered samples, which suffices for the separate joint tests.
Exclude any column separating H,L. On the coupled blue side H,V
use an ordinary witness receiving +,− from ordinary samples with
their generic rows to all columns. On the side N,V use witnesses
receiving +,+ and −,+ and −,−. They are tested separately.

The checker regenerates 7872 clauses, retains 198 and verifies
112 deductions in [the certificate](opposed_extra.json.gz)
by [unit propagation](../matching/octahedron.py), ending in conflict.
This excludes the negative mark at N.
