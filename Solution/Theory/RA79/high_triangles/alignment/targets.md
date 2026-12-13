# Finite covers of signed tails occur arbitrarily far out

Fix a blue direction < in a nonempty representation. A high probe is **silent** if it has no ordered red comparison to any low probe. Write N(x,d) for the ordinary neighbours of x with red sign d, and A(L) for the set of ordinary points having either red sign to a low probe L.

**Theorem.** Call x bad if the following holds for at least one sign d.

> For some p in N(x,d), finitely many sets A(L) cover every y in N(x,d) above p.

At least one of the following holds.

* Some silent high probe consists generically of bad points.
* Some N(u,c) has a lower tail consisting entirely of bad points.

The second conclusion holds whenever there are three silent high probes hitting one another. In particular, for a fixed choice of sign d the finite-cover property holds arbitrarily far out at one end. The covering family, the threshold and, in the statement about a whole lower tail, the sign can depend on x. Reversing blue gives the dual conclusions.

Run `python3 -B targets.py` and `python3 -B both.py` in this directory using Python 3.10 or later. We use the return rules in [README.md](README.md) and the two independence tests A and B from [both.md](both.md).

## Silent targets

A silent target at x of sign d is a silent high probe containing N(x,d). Absence of this target is equivalent to the displayed finite cover. Indeed the high probes containing N(x,d) form a compact set of ultrafilters. If none is silent, this set is covered by the open sets of probes containing A(L), over all low probes L. Take a finite subcover. If the uncovered ordinary points were cofinal in N(x,d), they would have a high limit by `signedThreshold` in [TailIteration](../../TailIteration.lean), contradicting the subcover. Conversely every high probe containing N(x,d) contains each of its upper tails.

Call x good if it has silent targets at both signs. Suppose every silent high probe consists generically of good points and good points occur coinitially in every signed neighbourhood. We will obtain a contradiction. This suffices since an ultrafilter selects a fixed missing sign. The number of bad points is at least the least of the upper and lower signed chain cofinalities, by the [cofinality argument](../../cofinal.md).

Throughout the proof **choose low probes only among those carried by good points**. Silence continues to mean missing every low probe, without restriction. Every ordinary point has a low target of each sign in the restricted family by coinitiality and the signed threshold lemma. Conditional choices from this family still yield a low marginal carried by good points.

The same-end incoming hits of [ThreeHits](../../ThreeHits.lean) can be chosen in this family. Start with low probes represented by the finite-test sampling in that lemma, taking samples among the coinitial good points on a signed chain. Given such a probe L, the proof of `incoming` produces an ordinary u with an entire signed lower tail in A(L), by [TailForcing](../../TailForcing.lean). For each finite test choose a good sample sufficiently low on that tail to pass the test. This gives another low probe of the required kind, hitting L. Thus we may iterate this step within the restricted family.

When sampling a conditional high companion after a low or silent high probe we may choose silent targets at generic ordinary samples. The marginal is silent. It is high by each finite test, and for each fixed low L it avoids A(L) since all the chosen probes do.

On silent high probes, missing one another is an equivalence relation by [SilentColours](../../SilentColours.lean). Comparisons across classes are red in both orders. There are at most three classes since any three classes give a cyclically oriented triangle. There is at least one silent probe by applying our assumption to a low probe. There are at least two classes since a silent high probe and a conditional silent high companion have a joint contact and hence different classes by [SilentPairs](../../SilentPairs.lean).

At a good x, all silent targets of a given sign belong to the same class by the red triangle rule. A class is detected on silent probes by missing a fixed representative. This tests membership of a fixed ordinary set in the ultrafilter. Consequently for a conditional silent companion the colour agrees with the generic colour of the targets at the first sample.

## The two possible palettes

For **two classes**, name them 0 and 1. Give a good x the type 2i+j if its positive and negative silent targets have classes i and j. A silent probe in class 0 has generic type 3 and one in class 1 has generic type 0. Indeed its two conditional silent companions both have the other class.

The first two tests in `targets.py` exclude an ordinary arrow between good points of type 0, and between good points of type 1. Swapping the colours excludes types 3 and 2 as well. For each ordinary vertex in order, choose its positive and negative silent targets. Option 2i or 2i+1 in `cases` adds a low companion and return at the positive or negative sign of target i, numbering targets from zero. These are the constraints of the independence test in [both.md](both.md) with either red sign allowed between different classes. Same-class high comparisons are blue. The same-colour mark rule uses only the silent pair by the [twins test](README.md).

For **three classes**, use the three representatives for the palette in [both.md](both.md). The two silent targets of each good x give the inputs of `Palette.pair`. Then `uniqueKind` and `genericKind` in [SilentTypes](../../SilentTypes.lean) give the six types Aᵢ,Bᵢ and the generic types of silent high probes. In detail, Aᵢ has target colours i+1 and i−1, while Bᵢ has both targets of colour i. Their codes are i and 3+i respectively. The ordinary samples of a silent high probe of colour i generically have type Aᵢ. This last fact follows just from comparisons to the other representatives, so in the three-class case the only assumption needed is coinitiality of good points in each signed neighbourhood. The independence tests A and B of [both.md](both.md) apply to good points without change, with all high choices restricted to silent probes.

In either palette every type is independent among good points. Each low and silent high probe thus has a generic type, and a joint red comparison between any two of these probes requires different types.

## A witness test for low hits

Take low probes P,L with [P,L] a red sign d. Take a conditional silent high companion Y at P with sign q, and another H at L with sign r. In each of the tests below these colours differ by construction, so [Y,H] is a red sign v. Include both mixed returns.

Choose an ordinary b from Y and then an ordinary a from P. We may take both points good, with their respective generic types and the prescribed comparisons to the early probes of the test. We can require a < b since Y is silent. Take an ordinary witness z with signs d from a and v from b. **No goodness assumption is made on z or on the middle probes of returns.** Their comparison labels are used without colours or types.

The function `problem` adds the triangle rules and return rules of [both.md](both.md), including the following restriction for a typed row with sign s to a return middle. Its silent high targets of sign s have colour different from the high endpoint since they hit that endpoint. The argument uses the return-sign rule and the blue side of the joint triangle. At a probe apply the same fact to a generic ordinary point.

Options 0 through 6 select additional companions at L+, P+, P−, Y+, Y−, H+, H− respectively. These and their returns are early probes. After selecting the ordinary points, option 10+3m selects a target of a for m below 4 and of b otherwise, with residues modulo four giving high positive, high negative, low positive and low negative respectively. The next two numbers select positive and negative companions of that target, with returns. The new probes are compared directly to a,b,z.

## Exclusion with two classes

Here d=q=+1. The tests exclude the following ordered hits.

| Test | P | L | r |
|---|---|---|---|
| 1 | 0 | 1 | −1 |
| 2 | 0 | 3 | +1 |
| 3 | 1 | 3 | +1 |
| 4 | 1 | 2 | +1 |

Applying also the interchange of colours and independence, the only possible positive hits are between successive types in the cyclic order 0, 2, 3, 1. Reversing red interchanges types 1 and 2, so a negative hit goes in the reverse cyclic order.

Impose these restrictions on all low ordered entries in the restricted family. The tests `order 02` and `order 10` now exclude a positive ordered hit from type 0 to 2 and from type 1 to 0. They use the two signed conditional silent companions of each low endpoint and then both signed low companions of each of those four probes, all with returns. Interchanging the colours and reversing red excludes all remaining hits. This contradicts the incoming-hit argument above.

## Exclusion with three classes

Here r=−1 and H has colour 0. The following are the excluded cases.

| Test | P | L | d | q | Rule |
|---|---|---|---|---|---|
| 5 | A₀ | A₁ | −1 | +1 | 0 |
| 6 | B₂ | A₁ | −1 | −1 | 0 |
| 7 | B₂ | A₁ | +1 | +1 | 0 |
| 8 | B₁ | A₁ | −1 | +1 | 1 |
| 9 | A₀ | A₁ | +1 | +1 | 2 |
| 10 | B₂ | B₀ | +1 | +1 | 2 |
| 11 | B₁ | B₀ | +1 | +1 | 2 |

Rule 0 imposes no further restriction. By tests 5–7, independence, rotation and red reversal accompanied by i ↦ 2−i, a low hit of sign d into Aᵢ must have source Aᵢ₋d or Bᵢ. This is rule 1. Test 8 and the same symmetries exclude Bᵢ as well, giving rule 2. Test 9 excludes the remaining possibility. Therefore every low probe covered by the incoming-hit theorem [ThreeHits](../../ThreeHits.lean) has B type. Choose a low hit of the kind given by that theorem, so both endpoints have B type. Rotation, red reversal and independence reduce to tests 10 and 11. This finishes the proof.

## Verification

The additional output lists each test, its clause count, the size of the selected subset if applicable, and the number of clauses checked by reverse unit propagation. The selected indices and clauses in `targets.json` are untrusted.

    00 18948 65
    11 18940 131
    test 1 112792 462 257
    test 2 75156 369 223
    test 3 127710 331 190
    test 4 64768 512 314
    test 5 100854 1364 804
    test 6 101218 536 371
    test 7 66354 641 351
    test 8 66554 720 383
    test 9 130600 998 663
    test 10 77065 409 181
    test 11 101329 706 275
    order 02 162195 52 35
    order 10 162195 54 39
