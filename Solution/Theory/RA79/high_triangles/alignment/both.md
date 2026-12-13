# Ordered red comparisons in both directions across the ends

In a nonempty representation, fix either direction as forward blue. There
are a high probe H and a low probe L with [H,L] red. Reversing blue gives
a low probe P and a high probe Q with [P,Q] red. The two pairs may differ.

This strengthens the [argument using both directions](README.md).
The following proof uses only the section *One direction with no hits*
from that argument and the return rules preceding it. Use Python 3.10+
and run `python3 -B both.py` in this directory. This checks the twins test
and eight new contradictions. The proof uses no assumption on the red
chromatic number and does not require simultaneous high red triangles.

## Six types of ordinary points

Suppose all high-to-low ordered comparisons are blue. The twins test,
[SilentPairs](../../SilentPairs.lean) and [the three contacts
theorem](../../PentagonApply.lean) give the three cyclic high classes
described in the linked argument. Use the numbers 0, 1, 2 modulo three.
For high probes of colours i,j the ordered comparison is the red sign
j−i if i ≠ j, and forward blue otherwise. If a low companion is sampled
after a high probe of colour i with sign d, every high probe of colour i
has mark −d at that return middle. Here a mark is the ordered comparison
to the middle.

For each ordinary x and each red sign r there is a high probe receiving
sign r from x. All such probes have a common colour. Otherwise sampling
two of them in order gives a red triangle with two equal signs from x.
If the positive and negative colours differ, sampling them in that order
forces the negative colour to be the successor of the positive one.
Thus the following six types exhaust the possibilities.

| Type | Code | Positive target | Negative target |
|---|---|---|---|
| Aᵢ | i | i+1 | i−1 |
| Bᵢ | 3+i | i | i |

Every probe has a type by taking the generic type of its ordinary
sample. A high probe of colour i has type Aᵢ, as seen by comparison to
fixed high probes of the other two colours. Thus a high companion drawn
after a low probe of type t with sign r has colour dest(t,r) from the
table. Indeed at a generic ordinary first sample the conditional high
probe has that colour and its ordinary samples generically have the
corresponding A type. This argument also applies to ordered red entries
with high second probe.

**Each type is independent.** Suppose x → y with both points of the
same type. By rotation take that type to be A₀ or B₀. Use four high
probes, the positive and negative targets of x, then those of y.
Add low companions with returns as selected by `separate`. Option 2i
selects the positive companion of probe i, and 2i+1 the negative.
The first two tests contradict these hypotheses. They only use the high
colours, the return rules, the blue high-to-low entries and the triangles
on these samples. Consequently all joint and ordered red comparisons
also have endpoints of different types.

## One witness for a low hit

Consider any two low probes P,L with [P,L] a red sign d. We will
eliminate all cases. By rotation L has type A₁ or B₀. Choose a conditional
high companion H at L with sign −1. Its colour is 0 in both cases.
Take a high Y of colour j in {1,2}. Make a finite list of probes
including P,L,H,Y, the return middle for L,H and any further companions
and middles specified by options 0 to 6 below.

Choose an ordinary b from Y and **then** an ordinary a from P. We can
ensure a < b since [Y,P] is reverse blue. Both points have the types and
the rows of their probes on this entire finite list. In particular a
has sign d to L, and b has sign v = −1 for j = 1 or +1 for j = 2 to H.
The blue pair a < b requires an ordinary z with signs d from a and v
from b. No red or blue monochrome triangle is prescribed by this demand.

Now add signed targets of a,z,b at either end and their conditional
companions. They may depend on all three ordinary points. The rows of
a and b agree with P and Y only on the earlier list. Every ordinary
point is compared to each new probe directly. There is no requirement
that a new probe be generic over some yet unchosen ordinary witness.

The formula in `build` uses types g and comparison labels e. In addition
to the rules above it enforces the following implication. If a point x
of type t has red mark r at a middle W with high endpoint K, then
dest(t,r) differs from the colour of K. Indeed choose a high target of
sign r at x. Its mark is reverse blue by the return-sign rule, so it
hits K by the joint blue side K < W. The same conclusion holds for a
probe in place of x by taking a generic ordinary sample. All middles
escape finite sets, as in [MixedSamples](../../MixedSamples.lean), so
labels from ordinary points to probes are always diversity labels.

## Elimination

For target A₁, the next four tests give the following impossible triples.

| Type of P | d | j used |
|---|---|---|
| A₀ | −1 | 1 |
| B₂ | −1 | 1 |
| B₁ | −1 | 1 |
| B₂ | +1 | 2 |

Reversing red and replacing each index i by 2−i preserves the target
A₁. This excludes A₂ with positive sign and the remaining three B
possibilities. Independence excludes A₁ itself. Rotating indices now
gives the rule used in the last two tests.

> For low P,L with L of type Aᵢ and [P,L] = d red, P has type Aᵢ₋d.

If L has type B₀, red reversal with i replaced by −i lets us take
d positive. The next test excludes this with any type of P. If L has
type A₁, the preceding symmetry allows d positive, so P has type A₀.
The final test excludes this too. Both use j = 1. This contradicts
[the existence of a same-end incoming hit](../../ThreeHits.lean)
applied at the low end. For this last step it suffices to choose one
low probe of the kind in that lemma.

## Reproduction details

Options 0 through 6 in `build` select conditional companions at
L+, P+, P−, Y+, Y−, H+, H− respectively. Option 10+3m adds a target of
ordinary point number ⌊m/4⌋ in the list a,z,b. In order of m modulo four,
the targets are high positive, high negative, low positive, low negative.
The following two option numbers add positive and negative companions
of that target. Every companion includes its return middle.

The checker regenerates each formula and uses `both.json` to select a
subset of clauses by zero-based index. It verifies the supplied extra
clauses one by one by unit propagation under their negations, then checks
a final conflict. The indices and clauses are untrusted. Selecting fewer
clauses can only weaken the assumptions. No solver is required for replay.
The last three columns give the sizes of the formula, subset and list of
extra clauses.

    A 18952 194 140
    B 18960 90 72
    0 to 1, sign -1 136600 1291 716
    5 to 1, sign -1 136190 790 460
    4 to 1, sign -1 170698 1652 1237
    5 to 1, sign 1 60280 604 368
    any to 3, sign 1 403350 2334 1190
    0 to 1, sign 1 212682 1026 366
