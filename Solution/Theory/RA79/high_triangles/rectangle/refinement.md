# A constant red sign with a common middle

In every representation **there are separated probes with opposite ordered red signs**.
On a countable base this gives a high set A and a low set B with
every red arrow going from A to B, after naming the signs. Both
sets meet every finite test at their respective ends. They can be
chosen as blue chains with all the common middle properties of
[the rectangle theorem](bridge.md).

## Opposite signs

The [opposite sign argument](opposite.md) proves this without a
colour hypothesis. The following extraction uses the resulting
three columns H,L,W.

## Preserving comparisons on a countable base

[ConstantMiddles.lean](../../ConstantMiddles.lean) proves this step
from the separated pair with opposite signs.

[RefineProbes.lean](../../RefineProbes.lean) proves a simultaneous
selection principle that applies even to a countable list of probes
Pᵢ. We may prescribe countably many sets belonging to each Pᵢ.
We obtain new probes Qᵢ containing those sets and satisfying

* [x,Qᵢ] = [x,Pᵢ] for every ordinary point x,
* [Qᵢ,Qⱼ] = [Pᵢ,Pⱼ] in all sampling orders,
* for every i distinct from j, on some rectangle of sets belonging
  to Qᵢ,Qⱼ the only possible labels from the first set to the second
  are [Pᵢ,Pⱼ] and the converse of [Pⱼ,Pᵢ].

For the last assertion the sets can depend on the pair of indices.
The new probes need not retain the original joint contacts.

For the construction, schedule sample number n of row i at time
`Nat.pair i n`. At each time t require the first t prescribed sets,
the generic comparisons from the first t ordinary points, and the
generic comparisons to the first t columns, including index t.
Also take the generic labels from all earlier samples whose column
tests included the current row. This only asks for a finite
intersection in the row's probe. Take a limit along the sample
numbers in each row. Every two rows, after discarding finite
prefixes, have the stated comparisons in time order.

Apply this to the separated pair with opposite signs. Choose as
prescribed sets those in the [three-chain conclusion](bridge.md),
so the separations and middle conditions survive restriction.
The entire rectangle has the same sign since the two possible
labels coincide. The refined probes still contain every test at
their respective ends by the first assertion and finite intersection.
Intersect the rectangle with the prescribed sets to get A and B.
The deductions leading to existence of the initial pair use
the external checks linked above.
