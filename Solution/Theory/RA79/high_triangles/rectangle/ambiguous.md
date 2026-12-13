# When every red rectangle has both signs

Assume that no high and low probes have sets forming a rectangle
of constant red sign. **Every return middle on a reciprocal
high-low pair separates that pair.** The joint comparison giving
the return can have either sign.

Indeed every reciprocal pair already has some separator by
[the companion argument](split.md). Thus it has a red rectangle,
and **both signs occur jointly**. Otherwise, by restricting sets
to exclude the missing sign, there would be a constant rectangle.

## Comparing an actual low target with another low sample

Suppose A has a joint comparison of sign d to a low probe B and
C is a conditional low companion of A in sign d. For any
nonprincipal column D the following combination is impossible.

    [B,D] = <,    [C,D] = >.

Take a joint sample x,y from A,B and the actual low target U
at x used to give C. Require y < D and [U,D] = >. The second
condition holds for generic x by the definition of the conditional
marginal. We have x to y and x to U both of sign d, so y misses U.
Since U is low, y > U. Sampling U and then D gives a blue cycle.
For high companions both blue directions are reversed.

## Proof of separation

Take a reciprocal pair H,L and a return with middle W. The
[equal sign case](../parallel/README.md) is known, so take
opposite ordered signs. If W fails to separate, exchange ends
and name the signs so that

    [H,L] = +,   [L,H] = −,   [H,W] = −,   [L,W] = >.

For the normalization, H cannot be marked > since it misses
itself, and mark + would put L below W, making L hit itself.
The argument for L is dual. Both marks cannot be red since both
joint signs between H and L occur and we could sample W last.

Choose a negative conditional low companion N of H. By the
return-sign rule [N,W] = <. Now H,N have **no joint positive
comparison**. Otherwise apply the comparison above to A = H,
B = N, C = L and D = W, using L itself as a positive companion
of H by the ordered hit. Thus H,N have no separator.

By [transfer](transfer.md), [L,N] = + and [N,L] = −. Thus
[H,N] = >, since the two joint signs on H,L exclude a common
ordered red target. With K a negative conditional high companion
of N and T its mixed return middle, transfer also gives

    [K,T] = <,    [N,T] = >,    [K,L] = >,    [L,K] = <.

Applying the comparison above to H,L,N,T excludes [L,T] = <.
Mark > would force L to hit K, and mark + would put N below T.
The remaining possibility [L,T] = − contradicts the test below.

## Verification

Number H,L,W,N,V,K,T from 0 to 6, where V is a middle on the
conditional contact of H,N. Use the displayed entries, both joint
signs on H,L, the conditional choices N,K and the
[sampling rules](../alignment/crossing.md). On the coupled blue
side H,V choose ordinary samples carrying their generic rows to
the seven columns. Choose witnesses receiving +,+ and +,−
respectively from those two points. Require the legal triangles
with each column sampled last, separately for each witness.

Run `python3 -B ambiguous.py` here with the standard library.
The [checker](ambiguous.py) regenerates 4618 clauses, selects 105
and checks 65 deductions in the [certificate](ambiguous.json.gz)
by [unit propagation](../matching/octahedron.py), ending in
conflict.
