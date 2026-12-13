# No four high supports can have pairwise disjoint sets of high hitters

Fix either blue end of a representation. Given **any four high supports**, some high probe has a generic sample lying in at least two of them. We make no finiteness assumption at either end.

The verification uses standard Python 3 and GNU C++17, with assertions enabled. Run

    g++ -O3 -march=native -std=c++17 all.cpp -o all
    python3 -B high.py | ./all

The expected output is

    Ordinary profiles 60
    One return 60
    Four returns 596 16 0

The run takes a few seconds. The Python program first verifies the structure of ordered probe comparisons and supplies the 88 ordinary profiles before pruning. The C++ program then checks edge consistency and mixed returns.

## Return signs

Use the high blue direction <, coded by 3, and the opposite >, coded by 4. Choose red directions 1,2. Write C_H(x) for the eventual label from ordinary x to a sample of H and use H also for the set of x with red label. Write [G,H] for the eventual C_H(x) at a sample x of G. These labels are ordered. High and low probes and their ordered comparisons are as in the fixed-anchor proof.

We use the following observation for both fixed and moving return endpoints. Take a joint ultrafilter on h<w<p where h has high marginal H. The point p is fixed, or has low marginal. Write W for the middle marginal. It is nonprincipal, as any fixed w can be tested by h. There exists an ordinary t with W<t generically. For fixed p take p. For low p, W cannot be high. Otherwise the two blocks W and the low support cover all ordinary points, because an ordinary point z outside both would give p<z<w<p. Failure of the high condition gives such a t.

If C_W(y)=r is red, **all sufficiently late r-neighbours of y belong to H**. As C_W(y) is red, y differs from t. Choose a fixed ordinary r-neighbour z above t by a mixed witness. Now W<z by W<t<z and comparability of W,z as same-sign neighbours of y. The same holds for every later r-neighbour z' of y, by comparability and the blue triangle rule. The path h<w<z' and the high test at z' force z' in H. In particular every high probe Q with C_Q(y)=r has [Q,H] red.

For a fixed p in H there is such a joint return, by choosing a middle for each generic h. Every y outside H above p has C_W(y) red, by the blue square p<y<h<w<p. If y,z both have this property and y sees z by a red sign d, then C_W(y)=3−d and C_W(z)=d by cyclicity. For high probes U above p and missing H in ordered comparison, W therefore has a forced red sign at generic samples of U. An arrow [U,V] of that sign must lead to [V,H] red, by the tail conclusion. The earlier sign at U is thus forbidden from equalling any [U,V] with [V,H] blue. Also, for any V above p missing H and [V,U] red, the sign at U must equal [V,U]. This is exactly the necessary condition in high.py function wall. The first row can be an ordinary p, or the row of a high probe sampled before these comparisons. For the latter, choose p generic on all relevant finite comparisons first.

## The four minimal supports

Suppose H_0,...,H_3 have no common high hitter for any pair. Each support has an incoming high hitter. Indeed, choose p in the support and y>p outside it, possible because the upper cone is not a block. Use the return-sign rule and the existence of high probes in each signed neighbourhood of y. Thus our four supports are incomparable.

Every other high support contains one H_i. Otherwise take its probe K and, in each H_i, a point p_i outside K. A generic sample x of K lies above the four p_i and hits at most one H_i. For every other index the return-sign rule forces a whole signed tail at x into H_i. Two such tails cannot cover three indices, since each sign at x occurs on a high probe.

Fix a representative G_i of each H_i. For a generic sample x of G_i use the same argument with all three other supports. It misses H_i and must hit one other H_{f(i)}, with sign d_i. Each of its two signed tails goes into a different one of the remaining two supports. Since G_{f(i)} realizes sign d_i at x, its row must hit the support assigned to that sign. Thus f has no two-cycle. The two signs d_i and 3−d_i respectively lead to H_{f(f(i))} and to H_j where j is outside the three indices i,f(i),f(f(i)). This assignment holds for every high probe realizing that sign at x. In particular, if [G_i,Q] is red, [Q,H] is red for that assigned support.

Pick a point p in H_j missing all other listed supports, by an incoming high hitter. Generics of G_i and G_{f(i)} lie above p and miss H_j. Using the return from H_j to p and [G_i,G_{f(i)}]=d_i, the sign at G_{f(i)} towards the middle must be d_i. This sign must lead into H_j. In a three-cycle j is outside the cycle, so d_i differs from d_{f(i)} around the entire cycle, impossible. Hence f is a four-cycle and d_i=d_{f(i)} at every vertex. Number the indices modulo 4 with f(i)=i+1. Reverse red if necessary so all d_i=1.

## Additional high probes

Every high probe Q hits some H_{t+1} generically. Indeed its support contains H_k for some k, so [G_{k−1},Q] is red, and the signed-tail assignments identify its target. Call t its row type. Its column on the G_i has potential entries 2 at t−2, 1 at t−1, and all other entries blue. At least one of the two potential entries is present. The label to H_{t+1} may initially be either sign.

In high.py project lists the six possibilities for each t. On adjoining this one probe to the four G_i, ordered triangles and wall reduce them to kinds 0,1,2. Kinds 0,2 have both incoming entries and differ only by the sign on H_{t+1}. Kind 1 is a copy of G_t on the original array.

For each t there is a probe of kind 0 or 2. To see this choose p generic in G_{t−2}, satisfying the two signed-tail assignments, and a high Q with C_Q(p)=2. Its type is t. The probes G_t and G_{t+1} lie above p and miss Q. For the return from Q to p the middle sign at G_{t+1} is 1 because [G_t,G_{t+1}]=1. Thus [G_{t+2},Q] is red because [G_{t+1},G_{t+2}]=1. This is the required entry at t−2.

The function extend tests all nine ordered comparisons for two extra probes on top of the original four. Kind 2 is incompatible with either kind 0 or kind 2 at the opposite type t+2. It is therefore excluded. Choose D_t of kind 0 at each t. For any two additional probes X,Y, their labels are those obtained by simply substituting their row types as row indices into each other's columns on the four G_i. The last loop of check_high verifies this. If two extra probes alone leave an ambiguity, it also tries the 81 ordered comparisons with one guaranteed kind 0 probe at the type opposite the kind 0 member of that pair. These checks allow coincident probes, since repeated indices are sampled independently.

On the eight columns G_0,...,G_3,D_0,...,D_3 the row of a type i probe has positive entries at G_{i+1},D_{i+1}, a negative entry at D_{i+2}, and all other entries forward blue. Moreover **H_i is contained in every support of row type i**. For if p belongs to H_i but misses such Q, Q is above p and misses H_i. Neither sign can work for the return from H_i to p. The probes G_{i+1},D_{i+2} realize the two signs from Q but both miss H_i.

## Ordinary profiles and edge checks

Record an ordinary x by its eight labels on these columns and two nonempty masks of the row types of all high probes seen from x with signs 1 and 2. For each pair of one type from each mask there must exist two probes at x witnessing those types and signs. Their kinds are unknown. The function signature tries all choices of the two kinds, adding copies of their columns and rows in the eight-probe array and checking ordered triangles and wall with first point x. At a generic sample of any type i high probe the eight labels are the row just described. The only possible mask pair consists of the singletons i+1,i+2, as checked by signature. Thus the full ordinary profile of a generic sample depends only on its row type. For ordinary points the masks include the types of all observed signs on the eight columns. This yields 88 possible profiles.

In all.cpp each row holds its column labels followed by the two masks in slots 12,13. For a prospective directed edge of label c between ordinary profiles x,y check the triangle at each column. For x→y red of sign 1, if x belongs to H_i then y's second mask excludes i. Indeed every probe of type i is red to x, so any such probe red to y would have to have label 1 from y. Dually if y belongs to H_i then x's first mask excludes i. For a blue x<y, at every recorded high support containing x and missing y, one of y's two masks consists entirely of row types that hit this support. This follows from the return to x. The tests are in edge.

The common pruning step retains an ordinary profile only if it sees every required generic profile by the prescribed label, and has an edge of each diversity label. For a set of alternative generic profiles one such edge suffices. It also checks requested simultaneous contacts. Every surviving edge x,y of label c needs a common third profile for each pair of diversity labels a,b to the third point making a legal triangle. Test only labels 1,3 and remove the reverse edge whenever removing one of these. All actual profiles and edges satisfy the tests at each step.

The first pruning also requires each type in either mask to have the indicated edge to the generic profile of that type. It leaves 60 profiles. Each has at most one H_i hit, and masks consisting of singleton types a,b with b=a or b=a+1. The pair restriction was already checked in signature.

## Four mixed returns

For each i choose h generic in G_i and then a low sample l with h→l of sign 1. This is possible on every finite low test at every fixed h. Take a return h<w<l. The resulting joint ultrafilter has a low marginal L_i and middle marginal W_i. Its simultaneous sign 1 need not agree with either ordered comparison. Where an ordinary point hits both G_i and L_i, the labels must be 1 and 2 respectively by cyclicity. A mark 3 to W_i forces a hit at L_i and mark 4 a hit at H_i. A red mark r requires the high type of sign r to be i−1 by the return-sign argument, since this is the only row type hitting H_i. These are the tests in marks.

First treat i=0, adjoining the two columns L_0,W_0 to the eight high columns. Try every assignment of the new labels to the eight high generic profiles and the full profile of the low generic. The high profiles of identical row type can have different labels on these new columns. Prune, demanding the simultaneous red contact between the indicated high and low generic profiles. W_0 is used only as a column. There are 60 surviving assignments. Rotating yields the following restrictions at each i.

* [G_j,L_i] is red just for j=i.
* In order G_i,G_{i+1},G_{i+2},G_{i+3} the W_i marks are 3,2,1,4.
* A low generic of L_i misses all H_j except possibly H_i. Its pair of types is (i,i) if it hits H_i, with the additional possibility (i−1,i) for a hit of sign 2. If it misses H_i, at least one type is i−1.

Now if an ordinary point misses H_j and neither type is j−1 it must lie in L_j by marks. Applied to the preceding list at L_i, this forces hits at L_{i+2} and at least one of L_{i+1},L_{i+3}. The diagonal at L_i itself is reverse blue. Enumerating these low rows with ordered triangle tests gives 596 matrices.

The last check projects away the four D columns, retaining all necessary ordinary profiles on the G columns with their two singleton masks. Try every low matrix, and the sixteen sign choices for [G_i,L_i]. Extend ordinary profiles by all four low labels, checking that each pair of endpoint labels admits at least one middle mark. Check the resulting eight columns. The generic rows for G_i are fixed and possible low generic profiles are allowed as alternatives. Sixteen choices of matrix and signs survive. Restore the four W_i columns by all possible marks at the ordinary points and the prescribed ones at the G_i. Select one full generic profile for each L_i and require the four simultaneous sign 1 contacts. No such choice survives pruning. This contradicts the initial assumption.
