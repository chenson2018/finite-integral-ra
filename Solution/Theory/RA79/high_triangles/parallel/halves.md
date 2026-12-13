# At most one end has unpaired probes hitting paired targets

Assume every reciprocal crossing has equal signs in the two
orders. A probe is paired when it has a reciprocal partner
at the opposite end. A crossing means an ordered hit from
one end to the other.

**It is impossible to have both a crossing from an unpaired
high probe to a paired low probe and one from an unpaired
low probe to a paired high probe.**

## Proof

Suppose both crossings exist. Orient red so [H,L] = + for
H high and unpaired, L low and paired. Let [K,M] = d for
K low and unpaired, M high and paired. As in the
[common component proof](same.md) the reverse entries are blue,
every crossing incident with H has sign + and every crossing
incident with K has sign d. Choose partners P of L and Q of M.
The signs in their respective reciprocal pairs are − and −d.

The two tests in `halves.py` differ from the tests in
[same.py](same.py) by interchanging the ends of the second
group and by the choices of ordinary witnesses. Run
`python3 -B halves.py` with standard Python. This gives d,
the number of clauses generated and the number of
[checked deductions](../matching/octahedron.py).

    -1 68692 1483
    1 74764 1695

Number H,L,P,K,M,Q as 0 through 5. Take mixed returns on the
four ordered comparisons H to L, P to L, K to M and M to Q,
with middles 6 through 9 respectively. Take conditional companions
at H,L,K,M with signs −,+,−d,d, each immediately followed by its
return middle. Thus indices 10 and 11 give the negative companion
of H and its middle. Use the [sampling and witness tests](turns.md)
without overlap. Every ordinary witness uses a joint blue side.
The [certificate](halves.json.gz) gives a conflict for each d.

## An unpaired target at an active end

There is another restriction under the same hypothesis.
Call a probe active when it sends at least one crossing,
and silent otherwise. If H,L are both unpaired and
[H,L] = +, **some probe at the end of L is silent**.

Take any negative conditional companion N of H at the opposite
end. By [the incoming crossing test](incoming.md), H hits N.
The sign is positive by the [unpaired probe theorem](unpaired.md).
Thus H,N admit joint red comparisons of both signs, one ordered
and the other conditional.

If N were paired, then H would hit N in only one order. By
[the joint sign theorem](neighbours.md) all opposite-end joint
neighbours of H, including N, would have a unique joint sign.
Hence N is unpaired. If N were active, every target of N would
be paired by the [two-crossing theorem](turns.md) on a path
starting with H,N. Apply the joint sign theorem again, now
to a one-way crossing from N to such a paired target. The same
contradiction proves that N is silent.

Consequently **if every probe is active, every unpaired probe
lies at the same end**, and by [the component result](same.md)
all of these probes hit targets in a single paired component.
There is at least one unpaired probe by [the finite
calculation](large.md).
