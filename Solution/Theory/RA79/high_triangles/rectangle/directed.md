# Orienting reciprocal pairs with no constant rectangle

Consider the high-low pairs satisfying all three conditions below.

* Both ordered comparisons are red.
* No nonprincipal column separates the pair.
* No rectangle on sets in the two probes has constant red sign.

This includes every reciprocal pair without a red rectangle, since
separation gives a [red rectangle](bridge.md).

**Every such edge has a unique orientation by the endpoint with a
red mark at a return. No two directed edges are consecutive.** This
requires no assumption on the number of colours needed at either end.

**Some ordinary region at the receiving end has a proper
four-colouring of its red graph.** In particular, if every region
at both ends requires at least five colours, every reciprocal pair
has a red rectangle. For a pair without a separator we even obtain
a rectangle of constant red sign.

## A stronger statement at the receiving endpoint

Take one edge. Exchange ends and name the two signs so that

    [H,L] = +,    [L,H] = −,    [H,W] = −,    [L,W] = >,

as in the [transfer result](transfer.md), with H high, L low and W
a return middle. Here [X,Y] samples X first. Thus we orient the
edge from H to L.

Take any high J jointly red to L, and any mixed return J,V,L
on this joint comparison. Then

1. **[L,V] = >.** In particular L hits J, by sampling L before the
   coupled blue side J,V.
2. **H and J have no joint red comparison.**

The first conclusion applied to J = H makes the orientation
independent of the return. Every edge entering L prevents a red
mark of L on any mixed return involving L. This rules out consecutive
edges. The second conclusion extends the restriction in the
[separated partner calculation](contact.md) to all high joint
neighbours of L. The two joint contacts being excluded need not
be witnessed in one sampling of H,J,L.

There is an ordinary consequence. Take some set A in H, a set B
in L and a high region R such that each x in R red to any member
of B has **no red edge** to A. To see that such sets exist,
otherwise take triples a,x,b in each choice of A,R,B with both
edges a,x and x,b red. Extend the corresponding filter to an
ultrafilter. The middle marginal is high and jointly red to both
H and L, a contradiction. It is possible that x itself belongs to A.

## Four colours at the receiving end

Take a negative conditional low companion N at H and its return S.
The mark [H,S] is either + or < by the
[conditional return rule](active.md). Apply the last two tests below.

* If [H,S] = +, no low probe G has [G,S] = >. Use the two red
  marks at S as two colours. A probe marked < hits N by sampling
  it before the coupled blue side S,N, so split this class by
  sign to N.
* If [H,S] = <, use as two colours the two signs to L. Of the
  probes missing L, take those sending + to N as a third colour.
  The remaining probes have no joint red contact with one another
  by the final test, so take them as the fourth colour.

Each class chosen by sign to a fixed probe contains no joint red
edge by sampling that probe last. To obtain an ordinary region,
apply the same rules to ordinary points. If every low test left
a monochromatic red pair or an unclassified point, an ultrafilter
limit would violate the rules at the low end.

## Proof of the restrictions

There is a nonprincipal Z with separate joint positive comparisons
H to Z and Z to L by [nonuniformPath](../../UniformRed.lean).
This uses the absence of a constant positive rectangle. We need
no further restrictions on Z.

Run `python3 -B directed.py` using the standard library. The
[checker](directed.py) regenerates the clauses, selects a subset
and checks the additional deductions in the
[certificate](directed.json.gz) by
[unit propagation](../matching/octahedron.py). The three counts
after each test name and sign are generated, retained and
additional clauses.

    marks 1 29162 489 225
    marks -1 29162 320 147
    positive 1 12071 7 3
    positive -1 12071 7 3
    negative 1 12071 314 155
    negative -1 12071 176 89
    colour 1 9984 81 55
    colour -1 125657 1818 806

Use H,L,J,W,V,Z at 0 through 5. Take a negative low companion N
of H at 6 with its return middle S at 7. Denote the joint sign
from L to J by d in the first six tests. Use both signs. Apply the
[sampling and witness rules](../alignment/crossing.md) with
overlap on probe rows. Every column is forbidden from separating
H,L. A tuple (i,j,r,s) in `extra` uses generic samples at i,j and
an ordinary witness receiving r,s respectively. The tuple (0,6,1,−2)
takes H followed by N, with the witness receiving + from the first
sample and lying below the second. This mixed demand is possible
for every diversity label between the samples. The other tuples
take coupled blue sides as in the [active probe tests](active.md).

* The `marks` tests deny [L,V] = >. They also take positive
  companions across the ends at L and J, each with a return middle.
* The other tests impose [L,V] = > and a joint positive or negative
  comparison respectively from H to J.

For the colour tests use J as a positive conditional high companion
of L. Keep the same N and the same path through Z. No mixed
witness at 0,6 is needed. In `colour 1` take [H,S] positive and
a low probe at 8 marked > at S. In `colour -1` take [H,S] = <
and low probes 8,9 with a joint positive edge in the proposed
fourth class. Add a positive low companion of J and both high
companions at 8 and 9, each followed by its own return middle.

All tests yield contradictions.
