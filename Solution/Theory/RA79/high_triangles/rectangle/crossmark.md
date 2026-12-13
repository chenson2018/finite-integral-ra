# Opposite mismatches force two separations

Let H be high. For each sign s suppose a conditional low companion
Nₛ of H in sign s satisfies [H,Nₛ] = −s. On the corresponding
conditional comparisons take any returns with middles Wₛ.

**Both pairs are separated by their own middles.** More precisely,

    [H,Wₛ] = <,    [Nₛ,Wₛ] = >.

Thus both pairs are reciprocal and have
[red rectangles](bridge.md). Both red signs occur jointly on
each pair, one by the conditional choice and one by the ordered
hit. In particular no ordinary point hits both H and Nₛ, since
sampling such a point before the two joint comparisons would
require two incompatible red triangles.

Indeed [H,Wₛ] cannot be > since H misses itself. A red mark of
sign s forces [Nₛ,Wₛ] = < by the conditional return rule, hence a
diagonal hit at Nₛ. A red mark of sign −s gives the same contradiction
by the ordered return rule. This leaves <. The finite test below
proves [N₊,W₊] = >. Reverse sign names for the other case.

Consequently every H satisfies at least one of these alternatives.

* For some sign s, [H,N] = s for every conditional low companion
  N in sign s.
* There are two separations as above, and H hits every conditional
  low companion in both signs.

In fact if any companion is missed, the [sign theorem](sign.md)
gives the first case. Otherwise failure of the first case gives
the hypotheses of the separation result directly. Either end can
be called high.

## Verification

Run `python3 -B crossmark.py` with standard Python and assertions
enabled. The [checker](crossmark.py) uses the
[sampling rules](../alignment/crossing.md) and verifies the
[certificate](crossmark.json) by unit propagation. The counts are
generated clauses, retained clauses and intermediate deductions.

    56279 572 210

Start at H with index 0. Add eight conditional companions in
order, appending each companion and then its return middle.
Parent indices and signs are

    (0,+) (0,−) (1,+) (1,−) (3,−) (5,−) (7,+) (7,−).

Use the [hit theorem](hit.md) at 0,1,7, each having two chosen
companions of opposite signs. Deny [N₊,W₊] = >. For ordinary witness
rows 17 and 18, take the coupled blue side 0,2 and require witnesses
receiving signs +,− and −,− respectively. Use side 1,2 with −,−
in row 19, and side 1,8 with +,− in row 20. These tests use separate
samples with their generic comparisons to the fixed columns.
