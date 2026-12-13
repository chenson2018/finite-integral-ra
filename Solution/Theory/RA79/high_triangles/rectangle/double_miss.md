# Opposite companions cannot both be missed in both orders

Take a high H and conditional low companions L,N in signs +,−
respectively. At least one of

    [H,L], [L,H], [H,N], [N,H]

is red. The same assertion holds with the ends interchanged.
This proves the part of the [two misses test](missed.md) used
in [the hit theorem](hit.md) directly. No ordered triangle at
either end is assumed.

## Construction

Suppose all four comparisons are blue. Take the two mixed returns
on these conditional comparisons, with middles W,V respectively.
The mark [H,W] cannot be < since sampling H before the joint
comparison W < L would contradict [H,L] = >. It cannot be >
by sampling H before H < W and using [H,H] = <. Similarly
[L,W] is red. Sampling W after the joint positive pair gives
[H,W] = − and [L,W] = +.

Number the probes H,L,W,N,V from zero. At an ordinary point of W
choose targets in both signs at both ends. Append the target
marginals in order high +, high −, low +, low −, each immediately
followed by its middle. For a high target q at p choose q < t < p
and for a low target choose p < t < q. The target columns are
5,7,9,11. At columns 1,3,5,7,9,11,13 in that order take opposite-end
conditional companions in both signs, positive first, again
appending each companion followed by the return middle. Column
13 is the positive high companion of L. This gives 41 columns.

All middle probes are free since an ordinary point cannot lie
above a generic high point or below a generic low point. A mixed
return middle reaches neither end by [extreme order](../../Extremes.lean).
For a middle coming from W the end of its target remains possible.
The Boolean `far` records whether the middle reaches that end.
If true, enforce the corresponding restriction on incoming labels
and allow its use as a target. Guard the
[mark rule](repeated.md#signs-at-a-middle) whenever a middle may
reach the end being tested.

## Retaining actual choices

Fix x,y,z simultaneously from the original joint return on H,L,W.
Thus x to y is positive and x < z < y. Keep the actual targets
and corresponding middle probes of the first eight choices,
in order, each time fixing the parent only. These are two choices
at x, four at z and two at y. They supply sixteen more columns.
The fixed-parent middle reaches neither end since it compares
in blue with both an ordinary point and a sample at the chosen
end. Apply the mark rule at these middles too.

Require x,y,z and the sixteen probes to have their respective
marginals' rows on the first 41 columns. This is the
[late sampling argument](hit.md). For each fixed column the
required set belongs to the marginal, hence to the corresponding
actual probe at a generic parent. Finitely many conditions at
each of the three parents can all be met on the original coupling.

Apply [ordered and joint sampling](../parallel/turns.md). On
the original mixed returns also use [overlap](../../CrossOverlap.lean).
Check the three ordinary edges against all columns sampled last.
Each ordinary witness is taken separately. The checker selects
entries from the following list of pairs with prescribed labels
received by the witness.

1. On each original return in order, use the first endpoint and
   the middle, then the last endpoint and the middle, with all
   four pairs of red signs for each side.
2. On x,y then x,z then z,y use only legal pairs of labels.
3. For each retained choice, use first the ordinary parent and
   the middle, then the target and the middle, with all four
   pairs of red signs.

The first and third groups use only jointly blue sides. Any probe
endpoints are sampled with generic labels to the 57 columns.

Run `python3 -B double_miss.py` here. The [checker](double_miss.py)
verifies the [certificate](double_miss.json.gz) by reverse unit
propagation. Counts give witnesses, generated clauses, retained
clauses and deductions.

    20 2911244 2315 881
