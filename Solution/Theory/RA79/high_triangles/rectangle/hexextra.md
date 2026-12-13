# An induced six-cycle determines the entire mixed graph

Take the bipartite graph of high and low probes with
[mixed red contacts](reciprocity.md), and merge vertices at
the same end having identical sets of neighbours. **If there
is an induced six-cycle then this reduced graph consists of
that six-cycle and a single isolated edge.** The proof also
fixes several same-end comparisons, as follows.

Use the notation of the [colouring argument](nohex.md), with
the six-cycle oriented

    H₀ L₀ H₁ L₁ H₂ L₂ H₀.

All indices in this argument are taken modulo three. Call a
probe external if it has no partner among the three cycle probes
at the opposite end. After rotation, every external high P and
every external low Q have the following ordered labels to the
cycle probes, in the order H₀,H₁,H₂,L₀,L₁,L₂.

    P    + < − > > >
    Q    < < < − + >

In addition [H₁,P] and [L₂,Q] are red. Here a bracket samples
the left vertex first. No restriction on the signs between
external probes is assumed.

## Proof

By the [colouring argument](nohex.md), every ordinary point
has a signed hit to the six probes. Colour each point by the
class of any one hit. By [noProperThree](../../Four.lean)
there is a monochromatic red edge. Its endpoints x,y must
have hits only at the high end and only at the low end,
respectively, after exchanging them if necessary.

After rotation and possibly reflecting the cycle with reversal
of red, x has a positive hit to H₀ in the chosen class. The
hit of y in that class is negative to L₀ or positive to L₁.
Take low targets of both signs at x and high targets of both
signs at y. Tests 0–3 prove that at least one of these four
targets must be external. Thus there is an external probe.

### External probes

Take an external high P and any partner Q, which exists by
[pairing](paired.md). Because the six columns cover ordinary
points by signed hits, they also cover a generic sample from P.
Hence P hits at least one H vertex. Normalize a hit to H₀
positive as before. Test 4 gives exactly the two displayed rows
as well as [H₁,P] and [L₂,Q] red. In particular Q is external.

The same argument starts with an external low and any partner
on reversing blue. In either direction the indicated pair of
rows in the original numbering is a rotation of the display.
Indeed reflection with reversal of red sends the display to
its rotation by one, and reversing blue while taking Hᵢ to
Lᵢ and Lᵢ to Hᵢ₊₁ sends it to its rotation by two, exchanging
the two roles. The extra two red entries transform accordingly.

So each external probe has a definite rotation. Its partners
are all external and have the same rotation. Test 5 proves
that every high and low of this pattern partner one another.
Test 6 rules out two different rotations, normalizing those
two rotations to 0 and 1 by cyclic permutation. Thus all
external probes form one complete bipartite component. In
particular the two rows in the display are realized after
one common renumbering of the cycle.

### The component of the cycle

Tests 7–9 show that a high probe X cannot have exactly one
partner among the cycle lows. The proof uses the external
pair P,Q. In particular, X misses Q since X is not external,
and both conditional low companions of X have some high
partner on the cycle. Otherwise X itself would be external.
Reversing blue and renumbering gives the dual result.

No probe has three cycle partners by [the orientation
argument](hexagon.md). Thus every nonexternal high probe can
replace exactly one Hᵢ in the cycle, and dually for low probes.
These conclusions hold for **any** induced six-cycle. To
check equality of neighbourhoods, replace Hᵢ by X and take
a nonexternal low Y. Its entries to the two unchanged high
vertices include at least one hit. So it has exactly two hits
to the new cycle highs, forcing the same contact status at X
as at Hᵢ. Every external low misses both. This proves equality
of the neighbourhoods of X and Hᵢ, and the dual argument
finishes the proof.

In particular all labels between the six classes across the
ends are fixed, including the signs of their red contacts,
by replacing one vertex at a time and using the unchanged
edges to fix the [orientation](hexagon.md). Likewise replacing
one vertex does not change the rotation of the external pair
since at least one of its two displayed rows is unchanged.

## Test details

The [checker](hexextra.py) uses the same six initial columns,
the six separators at indices 6 through 11 and the 48 ordinary
witnesses on their joint blue sides as in the
[colouring tests](nohex.md). Use the same sampling rules
without overlap. All separators prescribe both blue marks and
both joint blue sides. All conditional choices have their own
mixed return and their prescribed joint red sign. All mixed
orders agree on whether a contact is present, by reciprocity.

* Tests 0–3 use fixed points x,y with [x,H₀] positive, x
  missing all cycle lows and y missing all cycle highs. Tests
  0,1 use [y,L₀] negative and tests 2,3 use [y,L₁] positive.
  Take the actual edge from x to y positive for even tests
  and negative for odd tests, and only check it against
  columns sampled last. Use the four target choices in the
  proof, at x then y, positive then negative, each with its
  own bounded middle as in the colouring tests. Deny that
  any of these targets is external.
* Test 4 uses the normalized external P and partner Q at
  12,13 with a separator at 14. Append two conditional low
  companions of P, positive then negative, each immediately
  followed by its return middle. Deny the assertion of the
  two displayed rows and two additional red entries in a
  single clause. For any red edge, the two rows cannot
  carry hits of the same class at a common end, by tests 2
  and 3 of the colouring argument and signed independence.
  Use this restriction for the ordered comparisons, for the
  two conditional joint red comparisons and for the prescribed
  red edges from the sampled blue sides to their ordinary
  witnesses. In each case the endpoints can have their
  generic comparisons to the six initial columns.
* Test 5 takes P,Q at 12,13 with the displayed hits and
  misses at the opposite end, and denies that they partner
  each other. At P then Q take both conditional companions at
  the opposite end, each followed by its return middle.
* Test 6 takes two external pairs with their separators,
  indices 12–14 and 15–17. Prescribe rotations 0 and 1 and
  the corresponding extra red entries. The pairs miss across
  the ends of different rotations. Take additional ordinary
  witnesses on the four blue sides at their separators, each
  receiving all four pairs of red signs in separate tests
  as for the first six separators.
* Tests 7–9 use P,Q with their separator as in test 4, with
  the displayed hits and two additional red entries. At 15
  take X with a single cycle partner L₀,L₁,L₂ respectively
  and at 16 take a separator on this contact. Add positive
  and negative conditional low companions at X, each followed
  by its return middle. Use the misses and hits specified
  in the proof.

Run `python3 -B hexextra.py` here with standard Python. The
[checker](hexextra.py) regenerates the clauses and verifies the
[certificate](hexextra.json.gz) by
[unit propagation](../matching/octahedron.py). Counts give the
test, generated clauses, retained clauses and deductions.

    0 255883 2801 2120
    1 255883 2778 2022
    2 255883 2652 2078
    3 255883 2381 1732
    4 285161 4497 2949
    5 308922 7293 6560
    6 245461 161 94
    7 278061 1717 1066
    8 278061 1622 853
    9 278061 808 326
