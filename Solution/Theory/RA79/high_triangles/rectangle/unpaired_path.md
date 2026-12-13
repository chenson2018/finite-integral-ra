# Every unpaired probe sends its crossings to paired probes

**No crossing has two unpaired endpoints.** In particular every
end probe sends a crossing to a paired probe. For a paired
source take a reciprocal partner. For an unpaired source use
the [hit theorem](hit.md) and the assertion above.

## Proof

Suppose [H,L] = + with H high and L low, both unpaired. By the
[single sign theorem](unpaired_sign.md) all crossings incident
with either have sign +. Take a negative conditional low companion
of H. It is missed by H. The [incoming comparison test, case
zero](../parallel/incoming.md) then gives a low A hitting H.
Also L hits some high M.

Apply the [two-step theorem](../parallel/turns.md) to A,H,L.
There is a high K with [A,K] = − and [K,A] = +. Apply the same
theorem to H,L,M. Since H has no partner, M has a low partner Q.
Let s be the sign of [Q,M]. It is not necessary to prescribe the
sign from M to Q.

By [separation of reciprocal pairs](../parallel/separated.md)
take a separator for K,A and a separator for M,Q. For either
pair, sampling the separator after the two endpoints gives
the two joint blue sides of a mixed return. The joint red
sign used is the one obtained by sampling K before A for the
first pair and Q before M for the second.

## Finite verification

Number H,L,A,K,M,Q from zero to five. Use return middles at
indices six through ten on H,L and H,A and K,A and M,L and M,Q,
in order. The middle columns at eight and ten are the separators
just chosen. Take opposite-end conditional companions with a
return middle following each.

* For s positive take both signs at M, then the negative sign at Q.
* For s negative take negative companions at H,K,M, then the positive
  sign at Q. The first of these is missed by H.

Use [the sampling rules](../parallel/turns.md) without overlap.
Forbid a reciprocal partner or a separating column at H or L.
Exclude negative crossings sent or received by either. For each
joint blue side of every return take an ordinary witness for each
of the four pairs of red signs. Additionally in the negative
case sample H then K and take each pair of red signs allowed
by the resulting comparison. The guard in the code allows a
witness requirement to lapse when the signs are forbidden on
that edge.

Run `python3 -B unpaired_path.py` with standard Python. The
[checker](unpaired_path.py) regenerates the clauses and checks
the [certificate](unpaired_path.json) by
[unit propagation](../matching/octahedron.py). It gives s, the
generated and retained clause counts and the number of extra
deductions.

    1 219986 952 542
    -1 319128 1824 942
