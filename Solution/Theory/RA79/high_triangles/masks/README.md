# Twenty-seven masks in the six-type case

Assume some high region is free of simultaneous red triangles and all six high types occur. We use the following structural conclusions. Here 3 means forward blue, written <, and 4 means its converse. Red signs 1 and 2 are interchanged by reversal. A high probe hits a column when the ordered entry with the probe sampled first is red.

* A type ij has input i and output j. Its row hits exactly the columns of input j. All ordered entries from type ij to type ji have the same red sign D(ij), and D(ji) = 3 − D(ij).
* For any high H of input i choose a joint return h < w < l with low companion l selected after h, and with h to l of sign D(type H). Write W and L for the middle and low marginals. A high probe of input i has mark 3 on W, one of output i has mark 4, and a probe of type t involving neither has mark 3 − D(t).

These facts are used for all choices of the representatives. In particular the high probes compared against the six W columns may differ from the high endpoints of those returns.

## The test

Run the following here with standard Python 3 and GNU C++17.

    g++ -std=c++17 -O3 -march=native filter.cpp -o /tmp/filter79
    python3 -B check.py /tmp/filter79

The types occur in the order 01, 10, 12, 21, 20, 02. We report the signs for the three forward types 01, 12, 20. Cyclic permutation and red reversal reduce to 111 and 112.

For each type t choose one high representative H(t) and associated W(t), L(t). If W and W' come from inputs i and j with i ≠ j, then their two ordered comparisons are red. Indeed the high types ij and ji have opposite blue marks on the pair. Sampling a probe of either type before the two middle columns excludes one blue orientation. Consequently selecting one middle from each input gives three cyclic red edges in every sampling order. These entries are converse on reversing each pair, by keeping a third column last. Their signs are uniform between each pair of inputs, by keeping the other two columns fixed and varying one column. Let wd denote the sign for 0 to 1, thus also for 1 to 2 and 2 to 0.

The first four lines of output give the forward signs, wd, the initial number of profiles and the remaining numbers of masks after successive rounds.

    112 1 3623 0
    112 2 3971 0
    111 1 2649 0
    111 2 3972 105 27 27

Thus necessarily the forward signs are constant, and the middle triangle has the opposite sign. The last 27 lines list all remaining possibilities for the mask of an ordinary point.

## Masks and profiles

For ordinary x let p(t) be the set of labels from x to high probes of type t. This is nonempty and contained in {1,2,3}. Code the three possible labels by bits 1,2,4 respectively and add the bits for a set. The mask p consists of all six sets. Each red sign occurs somewhere. When type t hits type u and x sees both by red, those signs must be opposite by cyclicity. When u is the reverse of t the sign at t must equal D(t). These are the tests in `possible`.

For a generic ordinary sample x of a high probe of type ij, its mask has only 3 outside the types of input j. On ji its mask is the singleton D(ij), and on jk for the third index k it contains 3 − D(ij), possibly also D(ij). Here we use the uniform row property on ordinary points sufficiently high over finite tests. Every such point hits exactly the probes of its output class. For uniformity of the sign on ji, choose a fixed middle from input k. On the two reverse types ij, ji the marks are opposite red, so their ordinary red edges have sign D(ij) by cyclicity. Every high probe of type ji gives this edge at a sufficiently high ordinary point of type ij. Both signs have high witnesses, giving the assertion on jk. The case of singleton sets throughout is called split in the code.

At each ordinary x, record also its actual six labels h(t), w(t) to the chosen H(t), W(t). The function `local` uses the following restrictions for t of input i.

* A mark 4 forces a hit at H(t), since otherwise w < x < h < w.
* A mark 3 forces a hit at L(t), since otherwise l < x < w < l. If h(t) is red, it must then equal D(t) by the joint sign. Every high X of input i has mark 3 on W(t), hence hits L(t) by the same argument, with its sample taken first. Thus all red labels from x to probes of input i must be the same sign, opposite the label at L(t). Record that low label if determined, otherwise record zero and leave it unrestricted.
* A red mark r forces every high target of sign r to have output i by the return-sign rule.

For `marks_ok`, compare two red middle marks using wd. Also take each label to each type and check the triangle with its prescribed mark at each W(t). The generic profiles of a type are recognized by both their high mask and their middle marks.

## Testing edges

In `filter.cpp`, a red edge x to y of sign 1 requires signs 2,1 at any common red column. Apply this to h, w and the low columns known to be red at both ends. Also if y hits all high probes of a type, x cannot see that type by sign 1. Dually, if x hits all of the type then y cannot see it by sign 2.

For x < y, exclude marks 4,3 in that order on any one W column. Suppose some high probe H of input k hits x in the sense that x sees H by red, while y misses H. We know such a probe exists when this happens for a chosen column, when x hits the whole type and y misses some member, or when x hits some member and y misses the whole type.

Take a return from H to the fixed endpoint x. Its middle B is red to y by the blue square. If the sign from y is d then all high targets of y of sign d have output k. Further, for every high J of type t involving neither input nor output k the mark on B is 3 − D(t). To see this, mark 4 would imply a hit at H. Mark 3 is also impossible since some high probe K has mark 4 on B by the bounded-middle lemma. Then K hits H and would have to hit J too, although their inputs differ. Finally, the red sign D(t) would force the reverse type to hit H by the return-sign rule, also impossible. If y sees any such J by red, its label to J is therefore 3 − D(t) and d must equal D(t), by cyclicity. These conditions are computed in `compute_forces`.

## Pruning and changing representatives

Keep an edge only when every legal pair of diversity labels to a third point has a common witness among the remaining profiles. Keep a profile only if all four diversity labels occur and each label in each mask entry can reach a generic profile of that type. When x sees a high Q of type ij by label 3 but some high H with the same input by red, Q must have a split generic profile. Indeed a generic sample y of Q misses H and has x < y. The preceding return argument forces all targets of some red sign at y to have output i. The only such sign is D(ij), which therefore cannot occur toward jk. This explains the extra generic-profile test in the filter. All these deletions preserve actual profiles and edges, including when two endpoints have the same profile.

Finally, hold a single ordinary x fixed and choose each H(t) independently to realize any label in p(t) there. Every tuple h in the product of the six sets must survive with p in some profile. The mask itself is independent of these representatives. Delete masks failing this requirement, and repeat using the smaller list. When all forward signs are equal, cyclic rotation of the names is also available, so we may require survival in all rotations. The values printed are upper bounds on the possibilities.
