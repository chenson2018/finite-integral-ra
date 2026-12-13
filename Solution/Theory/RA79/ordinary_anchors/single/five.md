# Excluding five high supports at one end

**Claim.** Suppose each red sign at each ordinary point determines a unique unsigned high support. There cannot be exactly five high supports. Low supports are unrestricted.

Use the label and probe conventions of [the six-support proof](README.md#high-rows). The new ingredients here are a return to a fixed ordinary point and the enumeration of possible changes of high representatives. The low-probe calculation uses the same [C++ program](single.cpp) with `HIGH_COUNT=5`. From this directory, run

    python3 -B five.py

The driver [five.py](five.py) uses Python 3.10 or later, GNU C++17 and libstdc++ on Linux. It keeps assertions enabled and puts the executable in a temporary directory.

## Initial list

Suppose five distinct unsigned high supports Aᵢ occur. Fix high representatives Hᵢ, with indices 0,…,4. Write S(x) for the indices hit at a point or in a profile, Gᵢ for the generic high profile of Hᵢ and Gᵢⱼ for its entry at Hⱼ.

As before, each ordinary profile on these columns has one or two red entries, at most one of either sign. Both signs are available at a singleton by changing its representative. In a double hit the two opposite signs are independent of the representatives. A red edge between points with a common target j fixes their signs at j by the triangle rule for every choice of representative. In particular neither hit can be a singleton.

The function `matrices` assigns all possible generic profiles in order. Each diagonal entry is 3. On adding a row Gᵢ, test the edges of labels Gᵢⱼ and Gⱼᵢ to and from every earlier row Gⱼ. The function `compatible` imposes the preceding red-edge conditions. This gives 819,580 labelled matrices. Keep the first matrix in lexicographic order from each orbit under simultaneous permutations and global red reversal, leaving 3,515.

Every high support is nonempty by the [two-block obstruction](../../TwelvePoints.lean). Indeed choose a finite set F that cannot be covered by two blocks. If a high support misses F, take h above F, a low red neighbour l of h over F, and h<w<l. Each point of F missing the red neighbourhood of l satisfies l<x<h and is red to w by the blue square. The neighbourhoods of l and w would cover F.

If Aⱼ is strictly contained in Aᵢ, every profile hitting j must also hit i. No support has two strict supersets and no two strict inclusions can be consecutive because a point hits at most two supports.

For each i and j≠i with j absent from S(Gᵢ), suppose Aⱼ is not contained in Aᵢ. Fix a point in Aⱼ outside Aᵢ. A generic sample u of Hᵢ lies above it. The [signed-tail rule](../../TailForcing.lean) gives a whole sufficiently high signed tail at u in Aⱼ. Every high probe with that sign at u concentrates on the corresponding tail. The cutoff can be included in a high test since the signed neighbourhood is blue.

Thus, if Gᵢ is a double hit and the two target rows both miss j, then Aⱼ must be contained in Aᵢ. The function `initial` records all these implications and restricts ordinary profiles accordingly. It also requires each ordinary profile x to admit the edge of label x[i] to Gᵢ for every i.

## Returns to an ordinary point

Let H be a high probe and take h<w with h sampled from H. Use a middle marginal W with w<p for some fixed ordinary p. The probes H and W are the marginals of a joint comparison h<w. In particular W is nonprincipal since h high over any fixed w precludes h<w. Write C for the column of W and write [K,W] for the generic value of C on K.

Two observations apply to any such return.

* C(z)=4 implies z hits H, by the impossibility of z<h<w<z.
* If C(z) and the column of a high probe K at z have the same red sign d, then [K,W]=4 and [K,H] is red. Indeed z≠p. Choose a d-neighbour q of z with p<q by a mixed witness. The common signed neighbourhood at z is blue, so w<p<q implies w<q generically. A generic sample k of K shares this sign at z, hence q<k by highness and w<k by the blue triangle. Here k is fixed before sampling w. This gives [K,W]=4, so the first observation applies.

Now fix x of a given ordinary profile and h-index r in S(x). For generic h from Hᵣ we have a red edge with x, so we can choose h<w<x. This is a return as above with p=x. At each generic high row i, the mark is [Hᵢ,W]. The function `wall` propagates the value 4 starting from x. It is a finite form of the [common return argument](../../ReturnWall.lean).

Call a generic row y controlled if y hits r and either it hits only r or its other target j has Gⱼᵣ=3. Such a row cannot have a red mark. In the double case, each sign at an ordinary point of the row leads to a high probe missing Hᵣ, namely Hᵣ or Hⱼ. In the singleton case both signs can be obtained from representatives of r. Any such representative misses Aᵣ generically since its own self-label is blue. In both cases a red mark would contradict the second observation.

Starting with x, include each controlled row i whenever some included profile misses i. Indeed the included profile has mark 4 and a forward blue comparison to a later sample of Hᵢ, so the latter cannot have mark 3. This forces 4. Continue to closure. Repeated identical profiles can be stored once, since only their outgoing high labels are used.

Let I contain every i with Gᵢᵣ=3 missed by some included profile. Then row i cannot have mark 3 by the same blue comparison, nor 4 by the first observation. Its mark must be red. Test agreement of the following constraints.

* For j with Gᵢⱼ red and Gⱼᵣ=3, the mark at i is opposite to Gᵢⱼ by the second observation.
* For j in I a red entry Gᵢⱼ forces the mark at i opposite to that entry. A red entry Gⱼᵢ forces the mark at i equal to that entry. These are the two orders of sampling, followed by W.

Test every ordinary profile at each of its hits. Require all generic rows to remain and each pair of supports to be distinguished by some ordinary profile. This leaves 428 matrices.

## Changing representatives

For each remaining G and each j, replace Hⱼ by any other representative of Aⱼ. The resulting matrix must occur among the remaining orbits. Outside row j the only changes allowed are signs at singleton hits of j. The replacement's generic profile on the original list is exactly the new row j, since positions other than j are unchanged and the old and new columns at j have the same support. Thus `replacements` can tabulate all possible replacement rows Rⱼ by enumerating the surviving orbits and matching the unchanged data. The lists are upper bounds and include Gⱼ itself.

For each singleton row Gᵢ hitting j, take all indices k absent from that row for which some generic profile hits k and misses i. Their supports are not contained in Aᵢ. Choose the earlier witnesses for these indices simultaneously and sample a single u of Hᵢ above them. Each corresponding Aₖ contains a whole signed tail at u. The chosen Hⱼ realizes one sign there. For the other sign take one replacement representative of j. Thus the union of S(Gⱼ) and the targets of **one** row from Rⱼ must cover all these k. This is `covers`. It does not require the replacement sign at a fixed u to persist generically on Hᵢ.

Each C++ input line lists G, the current ordinary profiles and the five lists Rⱼ. Every list is preceded by its size. The [ordinary edge tests](README.md#ordinary-edges) use two adaptations.

1. For a blue edge x<y, every index in S(x) outside S(y) has a signed tail at y in its support. At a double hit y the two chosen representatives suffice. For a singleton hit j use Gⱼ and one row from Rⱼ as in the covering argument.
2. For a singleton hit j at x, require an edge of the opposite sign to an ordinary profile whose first five coordinates are a row from Rⱼ. This is the generic profile of a representative realizing that opposite sign at x. The low and return coordinates are free to vary.

The `high` pass uses just these five columns. It conditions on each surviving ordinary profile in turn, using the [slot test](README.md#second-pass) with five prescribed generic slots. Repeat the ordinary tests and conditioning while projected edges shrink. After each invocation of the program, discard matrices in which generic rows have disappeared or some two supports can no longer be distinguished. Recompute replacement lists on the reduced set and repeat the high pass until both the matrices and ordinary profile sets stabilize. Each stage is necessary for every actual choice of representatives, so a change of representatives always leads to a matrix in a surviving orbit.

## One low probe

Use [the low probe, mixed returns and projections](README.md#a-low-probe-and-a-return) exactly as for six supports, with five high positions, the two adaptations above, and one additional test in `ret`. For each mixed return h<w<l, some fixed p satisfies w<p generically. Indeed otherwise each point has mark 3 or a red mark. A mark 3 requires a hit on the low probe, so the red supports of that probe and W would cover the base, contrary to the two-block obstruction. Thus the second observation about returns applies. If a profile has the same red sign to W and high j, then the mark of generic row j must be 4.

In mode `first`, W is only a column. Run that pass, then recompute the high closure and replacement lists. Mode `full` runs the first pass with the updated lists and, where successful, also the [second pass](README.md#second-pass), prescribing W's profile and conditioning on single ordinary points. The ten contact bits must give 1023, and each singleton in the high columns can still request the opposite sign via a replacement. Neither the low column nor W needs any analogous uniqueness hypothesis.

## Results

The printed counts are numbers of matrix orbits. Each line starts from the matrices surviving the preceding line. The middle column after the input size is the count after the singleton covering test and before the C++ pass. The final column also checks that all supports are distinguished.

    Mode     Input   After covers   Survive
    high       428            193        85
    high        85             72        32
    high        32             24        19
    high        19             19        18
    high        18             18        18
    first       18             18        12
    high        12             12        10
    high        10             10        10
    full        10             10         0

One matrix survives the final C++ test, with just the following possible ordinary profiles.

    13323 23313 31233 33331 33332

Positions 0 and 3 are always hit together, as are 1 and 2. Thus the five high supports cannot be distinct. This concludes the one-end exclusion.
