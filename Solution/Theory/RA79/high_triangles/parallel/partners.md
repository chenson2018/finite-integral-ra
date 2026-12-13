# Incoming crossings at an unpaired source

Assume every reciprocal crossing has equal red signs in the two
orders. Let H be an unpaired high probe with [H,L] = + for a paired
low probe L. The [component result](same.md) gives [P,L] = [L,P] = −
and [P,H] = + for every partner P of L. Also [H,P] is blue.

**For every paired low N with [N,H] red, all its partners Q satisfy**

    [N,H] = [N,Q] = [Q,N] = [P,Q] = +.

**Every negative conditional low companion N of H that is paired
satisfies this conclusion as well.** All claims hold for every
choice of P,Q. In the first assertion N need not be a companion
of H.

Consequently **all paired N hitting H belong to one component**,
distinct from that of L. Indeed any two such N hit H with the
same sign, so miss one another in both orders. Their partners
both receive + from P, so they also miss one another in both
orders. By [the comparison of components](six.md), the two N
belong to the same component. This cannot be the component
of L, since P hits Q.

## Proof

If [N,H] is red then [H,N] is blue. The incoming sign must be +
by the [two-crossing rule](turns.md) for the path N,H,L.
Test 0 below rules out [N,Q] = [Q,N] = −. Test 2 then gives
[P,Q] = +, proving the first assertion.

Suppose instead N is a paired negative conditional companion of H.
Then the joint sign from N to H is +. The
[sign theorem on joint neighbours](neighbours.md) gives uniqueness
of that sign since H hits L one way. Thus H misses N, because
the only possible ordered crossing from H has sign + by the
[unpaired probe theorem](unpaired.md). If N misses H too,
[claim 2](README.md) at Q,N forces Q to hit H. Sampling Q before
the joint pair N,H gives [Q,N] = + and [Q,H] = −. Hence
[N,Q] = + too. Test 1 below excludes this configuration. The
first assertion now applies.

## Both signs within each component

Suppose every low probe is paired and every high probe sends at
least one ordered crossing. Then **for every paired probe a
generic sample has targets of both signs on the opposite side
of its own component**. This is the assignment used in the
[finite profile calculation](large.md), extended here to allow
unpaired high probes.

At a paired high probe the [original argument](three.md) applies
because all low targets are paired. At a low probe N suppose a
sign d is absent from the high side of its component on a set
belonging to N. Choose a high target of sign d at each ordinary
sample there and take the conditional high marginal H. It lies
outside the component since membership is detected by a fixed
mark. By construction N,H are jointly red in sign d from N to H.

If N misses H, every partner Q of N hits H by claim 2. Taking
Q before the joint pair yields [Q,N] = d. Then [N,Q] = d,
contrary to the generic absence of that sign. Hence N hits H.
This makes H unpaired because [different components](README.md)
have blue ordered comparisons across ends.

By hypothesis H hits a low probe L, necessarily paired. Name
the signs so [H,L] = +. The joint sign at H with N is unique
by the [joint neighbour theorem](neighbours.md), so [N,H] = d.
The first assertion gives [N,H] = [N,Q] = + for every partner Q
of N, again contradicting the absence of d.

## Finite verification

Run `python3 -B partners.py` with standard Python. The output
gives the case, generated clauses and
[checked intermediate clauses](../matching/octahedron.py).

    0 82710 41
    1 30226 108
    2 110286 211

Number H,L,P,N,Q as 0 through 4. Take mixed returns on H,L and
P,L, the negative comparison from H to N, and Q,N, with middles
5 through 8. The negative H,N comparison in tests 0 and 2 is obtained
by drawing N first. In test 1 it is conditional after H.

* Test 0 assumes the negative signs at Q,N. Take a negative
  conditional low companion of H at 9, a negative high companion
  of 9 at 11, and a positive high companion of L at 13.
* Test 1 assumes both misses between N and H, with [Q,H] = −
  and positive signs at Q,N. Take a positive high companion of
  L at 9.
* Test 2 assumes [N,H] = + and positive signs at Q,N,
  and denies [P,Q] = +. Take a negative low companion of H at 9,
  a positive high companion of L at 11, a negative low companion
  of Q at 13, and a negative high companion of 9 at 15.

Each added companion is followed by its own return middle. Use
the [sampling and witness tests](turns.md) with overlap on probe
rows in tests 0 and 2. The witnesses use joint blue sides.

There is one more ordinary sample x from H and a low probe K
chosen after x. Use the choice of negative low target at H that
gave the conditional marginal of index 9 in tests 0 and 2
and N in test 1. Let K be that target at x. We may take x with its
generic labels to all the probes already specified. We may
simultaneously require K to have the labels of its conditional
marginal to all these probes. Indeed for each fixed column the
latter comparison uses the ordinary sample from K first and that
column last. The assertion then follows by definition of the
conditional marginal and finite intersection at H.

Now take x < w < k for a sample k from K receiving sign −
from x. The marginal W of w is nonprincipal because a fixed w
cannot satisfy w < k generically at a low probe. This gives
[x,W] = < and a joint blue comparison from W to K. Only these
facts and ordinary comparison rules are used for the new middle.
In particular the earlier row restrictions on x and K were
imposed before introducing the new columns K,W. They make no
prescription about the generic row of H at these new columns.

In test 2 take also an ordinary y from N with y < x. This is
possible since x can be chosen with [x,N] = >. Take y with its
generic comparisons to the old columns, and choose an ordinary
witness z with y → z → x. Check all three edges against every
probe column including K,W, sampled last.

The ordinary witnesses on joint blue sides can be chosen after
including K,W in the comparison table. The
[certificate](partners.json.gz) gives a conflict in all three tests.
