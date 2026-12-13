# Silent probes at both ends force cyclic three-colourings

A probe is silent if it has no ordered hit to any probe at the
opposite end. Brackets [P,Q] sample P first and Q second. A hit
is a red comparison, either + or −. A joint comparison requires
only a coupling. Assume that H is silent high and L silent low
in a nonempty representation.

**Then each end admits a cyclic three-colouring on some ordinary
region.** At the high end use the label to H, and at the low end
the label to L. Give a blue label colour 0, a negative label
colour 1 and a positive label colour 2. Every red arrow goes from i
to i+1 modulo three. Moreover the silent probes form an independent
set for joint red comparisons at each end.

These conclusions give a one-sided alternative. If some end has
no region admitting a cyclic three-colouring, then at one of the
two ends **every** probe hits some probe at the opposite end.
A finite list of opposite supports covers an ordinary region there.
Indeed if no finite list and test worked, choose points passing
each enlarged test and missing each enlarged list. A limit along
an ultrafilter on these choices containing all tails is a silent
probe, since each ordinary support is fixed.

## Companions of H and L

For each sign s choose a conditional low companion Nₛ of H and a
conditional high companion Kₛ of L. Thus a sample of the parent
is followed by a target of sign s at the other end. For each such
choice take a mixed return, high endpoint below the middle and low
endpoint above it. Use Wₛ for the middle at H,Nₛ and Tₛ for the
middle at Kₛ,L. The [two misses test](missed.md) applies at both
parents, since each misses every opposite probe.

The test `both` below uses the [ordered triangles](../ordered_triangle.md)
at the two ends to prove

    [N₊,H] = [N₊,L] = −.

Reverse red or blue or both to obtain the following rules. The marks
at the companions follow from the two misses test.

    [Nₛ,H] = [Nₛ,L] = [Kₛ,H] = [Kₛ,L] = −s
    [Nₛ,Wₛ] = >,     [Kₛ,Tₛ] = <.

These hold for every choice. In particular, keeping K₊ fixed and
varying H, all silent high probes receive the same sign from K₊,
which proves independence. The same argument applies at the other
end. There is also an ordinary consequence. For generic h from H
and each s, every sufficiently low y of sign s from h has sign −s
to both H and L. Use the [signed tail argument](missed.md) at
each sign and each fixed column. Dually, at generic l from L
both signed upper tails satisfy the corresponding rule.

## The comparison table

In each of the pairs N₊,N₋ and K₊,K₋ the forward label is + and the
reverse label −. For instance N₊ has mark < at W₋ by the conditional
rule at H, so hits N₋. Its sign is forced by sampling H last.
Exchange signs or ends for the other entries. A pair Nₛ,Kₛ
cannot be jointly red since the probes have the same sign to H.

The test `patterns` gives the remaining comparisons listed below.
Each two-character entry records the two comparisons in the order
specified by its heading. The first two columns give the two
directions on the indicated pair, starting with N.

| N₊,K₋ | N₋,K₊ | H to K₊,K₋ | L to N₊,N₋ | H to T₊,T₋ | L to W₊,W₋ |
|---|---|---|---|---|---|
| +− | <> | +< | >− | >− | +< |
| <> | −+ | <− | +> | +> | <− |
| <> | <> | << | +− | −+ | −+ |
| <> | <> | +− | +− | −+ | −+ |
| <> | <> | << | >> | −+ | −+ |
| <> | <> | +− | >> | −+ | −+ |

In particular at most one of the indicated pairs has an ordered
hit, in which case the two orders are both red with converse
signs. The table makes no assertion of realizability.

## Colours and ordered directions

For a high X use the colour given by [X,H] as above. For a joint
positive comparison X to Y of high probes, the test `colour`
establishes

    ([X,H], [Y,H]) belongs to { (+,<), (<,−), (−,+) }.

It also shows that if an endpoint hits L it hits H with the same
sign. This applies to every high probe, since every such X has
some joint positive comparison to a high Y. Choose a positive high
target at the ordinary sample x from X and take the second marginal.
Thus among high probes, those hitting L form a subset of the
nonzero colours with the correct signs. Call them shared, and call a
nonzero probe missing L exclusive. Both nonzero colours have shared
representatives Kₛ.

The test `directions` proves two more rules for different colours.

* A nonzero probe hits every probe of colour zero. If the nonzero
  probe is exclusive then the reverse hit also holds.
* Between nonzero colours, every probe hits every shared probe of
  the other colour.

So two different colours can miss each other in both orders only
if both probes are exclusive. These rules also hold at the low end,
with H,L exchanged and both blue labels reversed.

If the first or second row of the comparison table occurs for
**any** choice of companions, there are no exclusive probes
at either end. The test `shared` proves this on the high end when
N₊,K₋ have the two displayed red comparisons. Reverse red for
the other case, and exchange ends and signs for the low end.

To pass to ordinary points, an incorrectly coloured red edge
arbitrarily high would give a joint red comparison contradicting
the colour rule on taking ultrafilter limits. Only labels to fixed
columns are used to colour the samples. Apply the same argument at
the low end.

## Verification

Run `python3 -B dual.py` with python-sat, or add `--stdlib` for
standard Python only. Keep assertions enabled. The [checker](dual.py)
uses the [sampling and witness rules](../alignment/crossing.md)
and applies overlap on probe rows. The [certificate](dual.json.gz)
supplies only untrusted indices and deductions. Each deduction is
checked by unit propagation under its negation. The counts below
are generated clauses, retained clauses and deductions.

    both       720683 8704 5843
    patterns    87674  671  351
    colour     157432 1536  805
    directions 157292 1501  764
    shared      72153  532  220

Number the first ten columns H,N₊,W₊,N₋,W₋,L,K₊,T₊,K₋,T₋,
starting from zero. In all five tests enforce silence of H and L.
The first test uses the two misses test in the weaker form encoded
by the clauses for each parent p. Each companion hits back with
the opposite sign or misses, they cannot both miss, and their own
marks are fixed by that choice. The high ordered triangle starts
at 10 and the low one at 13. Deny the conclusion for N₊.

All later tests impose the companion hits and blue companion marks
just proved. In `patterns` deny the six rows. In `colour` use
high probes X,Y at 10,11 with a joint positive contact, and deny
the allowed combinations of labels to H,L.

In `directions` take X,Y high at 10,11 with [X,H] = + by red
reversal. If [Y,H] = − require Y shared and X missing Y. If Y has
colour zero require X missing Y or X exclusive and Y missing X.
This enumerates the violations of the two rules. The `shared`
test takes a putative exclusive high X at 10.

For `opts` use parents 1,3,6,8 followed by the additional roots in
increasing order. Option 2i takes a positive conditional companion
of parent number i at the opposite end, and 2i+1 a negative one.
Append each companion then its middle. The first four returns
have middles W₊,W₋,T₊,T₋, followed by the new returns in order.
Entry 8k+4a+2b+c of `witnesses` uses return k and its high endpoint
for a = 0, its low endpoint for a = 1. Sample the coupled blue side
between this endpoint and the middle. Take an ordinary witness
receiving signs b,c respectively from those samples, with zero
denoting positive and one negative. All indices start at zero.
