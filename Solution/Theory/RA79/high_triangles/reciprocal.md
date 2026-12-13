# A pair of opposite ends with red comparisons in both orders

**Computer-assisted theorem.** In any nonempty representation of
79₈₃, fix the forward direction of blue. There is a high probe H
and a low probe L with both [H,L] and [L,H] red. We call such a
pair reciprocal. In ordinary points this gives an increasing blue
chain x₀,x₁,… and a decreasing blue chain y₀,y₁,… with every
cross-comparison red. Either all cross arrows point the same way
between the chains, or the direction changes along the diagonal.

One can prescribe **any sequence of finite tests** F₀,F₁,… before
choosing the points. At index i, xᵢ is above or red to every point of
Fᵢ, and yᵢ is below or red to every point of Fᵢ. The same pair of
probes and signs works for every such prescription. This is a
necessary condition. It leaves open existence of the representation.

## Proof

A probe is an ultrafilter on the ordinary points. A high probe
contains the high region for every finite test, and dually for a low
probe. We write [P,Q] for the label obtained by sampling first from
P and then from Q. A crossing is a red ordered comparison between
opposite ends.

1. The [ordered triangle theorem](ordered_triangle.md) gives three
   probes at each end whose three comparisons in one sampling order
   are all red. By the [crossing theorem](alignment/crossing.md),
   if there is no reciprocal pair, there cannot even be two
   consecutive crossings P to Q and Q to R.
2. Under that condition [each end has three cyclic colours](nopath/README.md).
   Each crossing source uses a single sign to cross, and two sources
   at one end have the same colour exactly when those signs agree.
3. There are [crossings in both directions](alignment/both.md).
   With these crossings [the two colourings can be aligned](palette/README.md).
   Three ordinary witness tests in that argument then give a
   contradiction. Consequently two successive crossings exist.
   Step 1 supplies the reciprocal pair.

For the ordinary conclusion let d = [H,L] and e = [L,H] in the
notation ±1 for red signs. At each index first choose xᵢ from H
and then yᵢ from L. Each point can be required to have both of its
ordered outgoing labels to the two probes and to realize the labels
prescribed by all earlier samples. These are finitely many generic
requirements. The self-comparison at an end is blue since the red
triangle rule forbids a red self-comparison. Thus for i < j we get
xᵢ < xⱼ and yⱼ < yᵢ. The cross sign from xᵢ to yⱼ is d for i ≤ j
and −e for i > j. The conclusion follows. This extraction is proved
in [CrossLadder.lean](../CrossLadder.lean) as `crossChains`.
The stronger lemma `Joint.chains` permits a separate diagonal label
at each index whenever that label is achievable in a joint sampling
of H,L with the same marginals.

If the ordinary base is countable, take the increasing finite tests
to exhaust it. Any free ultrafilter on the indices gives a high
probe on the first chain and any other free ultrafilter gives a
low probe on the second. For each fixed index all sufficiently
late terms of the other sequence have the prescribed label. Thus
any two choices still give a reciprocal pair with the same signs d,e.

## Reproduction

Run from the repository root using Python 3.10 or later with
`python-sat`, assertions enabled and GNU C++17 available.

    bash Solution/Theory/RA79/high_triangles/verify_ordered.sh
    bash Solution/Theory/RA79/high_triangles/verify_mixed.sh
    lake build Solution.Theory.RA79.All

The second script also checks related results on the possible shapes
of crossings. Within it the tests used directly here are
`alignment/aligned.py` (the twins test), `alignment/both.py`,
`nopath/colour.py`, `palette/palette.py` and `alignment/crossing.py`.
All five support replay by unit propagation in standard Python.
Some earlier stages of the ordered triangle argument use solver
answers directly. Lean verifies the extraction given reciprocal
probes. The existence proof above still uses external calculations.
