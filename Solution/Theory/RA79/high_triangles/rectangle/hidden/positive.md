# Excluding the remaining signs at a one-way crossing

Suppose H is high, L low and [H,L] = +, [L,H] = <. We exclude
a low N with [H,N] = − and [N,H] = +. The
[negative companion argument](negative.md) forces exactly this
pattern at any reciprocal negative conditional companion of H.

## The initial comparisons

Choose a high partner B of L by [pairing](../paired.md).
Take [separators](../../parallel/separated.md) T of B,L and S
of H,N. Sample y from L and x from H in that order, giving
y < x. Choose a path x → z → y of positive red edges. As in
[the first test](negative.md), the marginal Z is nonprincipal.
No assumption about its end is needed.

At a generic sample of H take L and N themselves as the positive
and negative low targets. This is possible because of the two
ordered hits. The two choices give blue middle marginals W,V.
The first nine columns, indexed from zero, are

    H L W N V B T S Z.

Take four conditional choices at Z, each giving a target marginal
followed by a middle marginal. In order, the targets have these
ends and signs from Z.

| Target index | End | Sign |
|---|---|---|
| 9 | high | + |
| 11 | high | − |
| 13 | low | + |
| 15 | low | − |

For a parent p and a target sample q, choose the middle t with
q < t < p for a high target and p < t < q for a low target.
The middle is free since a fixed point cannot be above a generic
high sample or below a generic low sample. We impose no boundedness
or return-sign assumption on these four middle marginals.

At each of 1,3,5,9,11,13,15 take conditional targets at the
opposite end in signs +,−, in that order. Append each target and
its middle, obtaining 45 initial probes.

## Keeping the choices on the same red path

Fix x,y,z on the original coupling, keeping the following probes.

* At x keep just the middles against L,N at 45,46 respectively.
* At y keep the actual targets and middles for the two choices at
  L, at 47 through 50.
* At z keep the actual targets and middles in the displayed table
  order, at 51 through 58.

The three points and all kept probes are required to have the
rows of their respective marginals on the first 45 columns.
These are finitely many generic conditions at each point by
[late sampling](../hit.md). They therefore hold simultaneously
on a member of the coupling. The comparisons from each point to
its targets and middles are prescribed, as are the joint blue
comparisons between these middles and their targets.

Use the [sampling tests](../../parallel/turns.md) without overlap.
Apply the ordered and conditional sign rules to W,V, the fourteen
mixed middles at 18 through 44, T,S and all eight kept middles.
T and S can be sampled after their respective endpoints. Each
kept middle is free and bounded by the
[fixed-parent argument](../paired.md). Its fixed parent excludes
one end, and the joint comparison with the target excludes the
other.

## Witness tests

The [checker](positive.py) requests seven witnesses. Each entry
(i,j,a,b) takes a witness receiving labels a,b from the indicated
samples. On the fixed ordinary pairs x,y and x,z it uses +,+ and
−,> respectively, legal since y < x and x → z. On the blue
sides L,W and H,V and 29,30 use +,+ and −,+ and +,+ respectively.
Finally on x,45 and z,58 use +,− in both cases. Sample the joint
sides with their generic rows on all 59 columns. For a fixed
ordinary endpoint take just the other sample with its prescribed
comparison. Check each witness against all columns sampled last.

Run `python3 -B positive.py` here with standard Python and
assertions enabled. It reconstructs the clauses and verifies
the [certificate](positive.json.gz) by
[unit propagation](../../matching/octahedron.py). The counts of
generated clauses, retained clauses and deductions are

    2073945 8605 4879
