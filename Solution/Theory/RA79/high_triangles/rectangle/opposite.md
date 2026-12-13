# A separated pair with opposite ordered signs

**In every representation there are a high H, a low L and a
nonprincipal W with**

    [H,L] = +,    [L,H] = −,    [H,W] = <,    [L,W] = >,

up to naming the red signs. The bracket samples the left probe first.
A pair with the last two comparisons is called separated.

Thus the [common middle theorem](bridge.md) and the [constant
direction theorem](../parallel/extra.md) can use **the same pair**.
On a countable base there are three disjoint blue chains A,B,C.
The chains A and B meet every finite test at the high and low ends
respectively. All arrows across them are red in a single direction.
For every two finite subsets of A and B there are infinitely many
members of C above the first subset and below the second subset in
blue. Two fixed ordinary bounds suffice for all of C. See the
[selection argument](refinement.md).

## Proof

Suppose no separated pair has opposite ordered red signs.
Obtain a reciprocal pair with opposite signs by the
[component calculation](../parallel/extra.md). Take a return on
an ordered contact. Orient the ends and the red signs as in
[transfer](transfer.md) to obtain

    [H,L] = +,    [L,H] = −,    [H,W] = −,    [L,W] = >.

Take a negative conditional low companion N at H. We have
[L,N] = + and [N,L] = − by transfer, and [H,N] = − by the
[ordinary witness argument](../parallel/blue.md). In particular
H,N are not separated. Otherwise [N,H] is red and must be +
by sampling N,H,L in that order. This would give a separated
pair with opposite signs.

Take a negative conditional high companion K at N with return
middle T. By transfer we have

    [K,T] = <,    [N,T] = >,    [K,L] = >,    [L,K] = <.

Finally take a positive conditional high companion P at L and
a positive conditional low companion at P. Apply the
[separation rule for parallel pairs](parallel_target.md) twice.

* We cannot have [P,L] = [L,P] = −, since [L,H] = − would then
  give separation of H,L.
* We cannot have [K,N] = [N,K] = [N,H] = +, since this would
  give separation of H,N.

The following small calculation excludes all remaining cases.
Exchanging the ends back if necessary gives the stated result.

## Verification

Run `python3 -B opposite.py` in this directory. The [checker](opposite.py)
generates the clauses, uses the indicated subset and verifies the
[certificate](opposite.json) by [reverse unit propagation](../matching/octahedron.py).
The counts of generated clauses, retained clauses and extra deductions are

    27618 298 172

The eleven columns, in order from zero, are

    H  L  W  N  V  K  T  P  S  Q  U.

V,S,U are the return middles for N,P,Q, with Q the last companion
at P. The contact at H,L can use L as a constant positive target
at generic samples of H. Even if W came from the reverse sampling
order, only its joint sides are used. The entry for L among the
conditional companions just imposes the ordinary return-sign rule
on the ordered hit from H to L.

Use the [sampling rules](../parallel/turns.md) with
[overlap](../../CrossOverlap.lean) also for each ordinary witness
as first row against a probe. Impose the two exclusions above
and forbid opposite signs at pairs separated by a middle column.
The additional rows are independent ordinary witnesses. The
two signs in the right column are measured from each endpoint
to its witness.

| Samples | Signs |
|---|---|
| H then K | +,− |
| L then W | +,+ |
| N then H | −,− |
| N and V on their joint blue side | −,+ |

For each ordered sampling use the witness requirement only when
its triangle with the sampled comparison is legal. The code
implements this by including the alternative illegal labels in
each clause involving the two prescribed witness signs. In the
last row the triangle is always legal. Each sample retains its
generic comparisons to all eleven columns.
