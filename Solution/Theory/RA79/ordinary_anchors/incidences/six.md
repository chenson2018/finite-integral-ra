# Six classes at one end

Suppose the high end has six unsigned classes. Assume throughout that at neither end can distinct classes have the same red sign at an ordinary point. The seven-class check gives at most six low classes. We first prove that the six high generic rows have a unique signed matrix up to relabelling, independent of all choices of representatives. We also compute the possible extensions by one low probe at a time. The argument applies with blue reversed to a low end of size six.

## Reproduction

Use the graph generator from the incidence checks, GNU C++17 with libstdc++ and assertions enabled, and Python 3 with assertions enabled.

    g++ -std=c++17 -O3 -Wall -Wextra incidence.cpp -o incidence
    python3 -B graphs.py 6 | ./incidence 6
    g++ -std=c++17 -O3 -Wall -Wextra one.cpp -o one
    python3 -B one.py > out

The incidence calculation took about 19 seconds and the one-sided calculation about 40 seconds here. The latter script accepts a path to the compiled executable as an optional argument.

## Closing the incidence calculation under changes of representative

As in the seven-class check, let P(a) and N(a) be the unsigned high and low targets of the generic row of high a. Run exactly the seven-class tests with six high indices and six available low positions, including positions with no incoming high indices. The six counts in the notation of the eight-class calculation are

    485 361 82 1284414 98424 40956

The 40,956 surviving assignments include the choices of incident sets B. For every assignment and every row a with P(a)={i}, record **all** choices p,l passing the alternate representative test of the seven-class calculation. The actual change of representative at i must occur among these. Its new unsigned matrix is obtained by replacing P(i),N(i) with p,l and keeping every other row. Indeed all high and low unsigned supports are unchanged, as are the sampling probes for all rows other than i. The old W probes still constrain the replacement in the alternate test. The new selection can choose fresh W probes for its own incidence calculation.

The key of a matrix consists of P as a sequence of high target masks, followed by the six low columns of N as masks on the high indices. Take the lexicographic minimum under simultaneous high permutations, with the low columns sorted for each permutation. This identifies matrices under relabelling of either end, including the positions with no incoming high indices. The function `canonical` skips a permutation as soon as a high prefix exceeds the current best.

Start with all assignments. If some required change at a has no possible replacement key among the current assignments, delete the assignment. Repeat to stability. No actual configuration is ever deleted, since its replacement would also be an actual configuration. The key ignores incident sets, and each change can use its own replacement. The final lines before the six counts are

    40956 states, 1705 keys, 12529 retained
    12529 states, 129 keys, 12527 retained
    12527 states, 128 keys, 12527 retained
    shape 6 5 24 5 6 24
    shape 6 9 48 48 6 9
    shape 6 24 24 33 33 6

The high masks of each remaining key are the canonical form of one of the following three sequences. The checker verifies this comparison explicitly using `canonical`.

    6 5 48 48 5 6
    6 9 48 48 6 9
    12 12 48 48 3 3

In every sequence the rows target three distinct unordered pairs, each occurring twice. Therefore changing just one representative keeps **every unsigned high row fixed**. Only its own row could change, and multiplicities must stay even. Moreover all other signed high rows stay fixed, because their two distinct targets force their signs independently of the representatives of those targets.

## Signed high matrices

High positions have blue label 3, low positions have blue label 4 and the two red labels are 1 and 2. For each of the three shapes, `one.py` chooses the two opposite signs on each pair in both ways. For a matrix G, the label from row i to a later sample of high j is G[i,j]. For every i,j,k the three entries G[i,j], G[j,k], G[i,k] must form an allowed triangle in that order. Only the all-red test is necessary at this stage, since all blue labels are 3. Take one representative under simultaneous permutations preserving the shape and global red reversal, in lexicographic order within each shape. This gives 18 matrices in the displayed shape order.

## The one-sided test

A probe here is nonprincipal. Its signed column gives the eventual label from each ordinary point to a sample of the probe. On a finite list of columns its generic row is the profile on a large set of its samples. For independent sampling, a fixed ordinary profile x has an actual edge to the generic row of probe j with label x[j]. The two orders of sampling probes need not agree. For an actual edge of label c between x and y, sampling any probe j last requires T(c,y[j],x[j]). With arguments c,b,a, the condition T is c=b≠a on three red labels, c≠b or c=a on three blue labels and always true otherwise.

The first run of `one.cpp` makes the following checks.

1. Enumerate ordinary high profiles with one or two red labels, at most one of each sign. For a fixed list of probes and prescribed generic rows, `support` starts with the triangle rules for every column and excludes a red edge sharing a high target when either endpoint has a singleton. It also respects earlier restrictions on edge labels between the corresponding shorter profiles. Remove an ordinary profile if it lacks any of the four incident labels or a required edge to a prescribed generic row. Every prescribed generic row must survive with a forward blue edge to itself. Indeed it occurs on infinitely many ordinary points, and two distinct occurrences have the same red sign to a high probe, so are blue to each other. This applies also when rows have been decorated with another column.
2. If an ordinary profile has singleton high target i, require an edge of the opposite red sign to a profile with the same **unsigned high targets** as the generic row of i. A representative of i giving the opposite sign at that ordinary point exists. Its generic profile on the original list satisfies this target condition by the invariance proved above. At i itself the original and replacement columns have the same unsigned support, so the replacement generic misses the old i as well. No invariance of its low or middle labels is imposed.
3. For each surviving edge of label c, and each a,b with T(c,b,a), some surviving profile must receive labels a,b from its endpoints. The witness can have the same profile as either endpoint. Delete an unsupported edge together with its reverse. Processing c=1,3 suffices by reversal. Iterate the profile and edge tests to stability. The bitsets in `support` implement these intersections. An actual representation retains all its profiles and edges in each iteration.
4. Add a single low probe L. Its generic high profile must be among the surviving ones, and its low self-label is 4. Enumerate the labels from all six high generic rows to L in {1,2,4}, with at most four red by the incoming bound. Check the column triangles and decorate the ordinary profiles with every compatible low label. Apply the preceding tests.
5. A simultaneous mixed contact of sign d between high i and L is an ultrafilter on pairs h,l with the two given marginals and label d from h to l. Such a contact is mandatory if the generic high row of i has label d to L or the generic low row has label 3−d to i, by the two orders of independent sampling. Choose a return h<w<l and use its middle marginal W as an extra column. At a point red to both endpoints, the endpoint labels must be d and 3−d. A W label 3 requires a red label to L, and a W label 4 requires a red label to i. A red W label must be opposite to any red endpoint label, by the overlap lemma. A singleton at i therefore cannot have a red W label. These are the tests in `opt`.
6. For each mandatory contact, `ret` tries all admissible W labels at the six high and one low generic rows. Decorate ordinary profiles with every compatible W label and apply the same profile and edge tests. Require an edge of label d between the two decorated generic rows, since both endpoints may simultaneously be sampled in their respective generic sets. W is used only as a column. No generic row of W is prescribed. Union all surviving ordinary edge sets projected back to the first seven coordinates over the choices for this contact. Intersect the results for the different mandatory contacts, and repeat until stable. Projection is valid since any actual choice of W works for the whole ordinary graph. For each additional prospective simultaneous contact, apply its return test separately.
7. Every fixed high i can be paired in either sign d with some low probe, allowed to depend on i,d. Indeed for each ordinary h take a low probe M(h) with label d from h. Sample h from high i, then l from M(h). The second marginal L is low and the mixed contact has sign d. Moreover, for some high profile q the generic high profile of M(h) is q for almost every h of i. Thus L has generic high profile q too. An ordinary h of the generic high profile of i also realizes label d to some M(h) of this profile q. The arrays `matches` and `allowedLow` test the two requirements with common q. They do not identify M(h) with L.
8. For each i,d, take the union of surviving projections to the six high coordinates over low choices capable of that contact. Intersect these unions over i,d. Require each ordinary high profile to have access to both red signs over the possible low probes. Repeat the high calculation if the edge set shrinks. Each actual high edge survives all these projections.

The twelve contact bits have positions 2i+d−1, with i starting at zero. All twelve are necessary, giving mask 4095. The masks in the first run are

    3888 3903 3888 3903 195 255 0 60 255 0 60 255 4095 60 4095 4095 4095 4095

For the last four matrices, all surviving ordinary profiles have high targets among {0,1}, {2,3}, {4,5}. The Python script checks this directly. Two points targeting the same pair cannot be red by the red overlap rule. Colouring by this pair gives a forbidden proper three-colouring.

## The unique high matrix and final table

Only the matrix at zero-based index 12 remains.

    312333 233133 333312 333312 312333 233133

Simultaneously exchanging 0 with 1, 2 with 3 and 4 with 5 realizes global red reversal. Consequently the remaining matrix is unique up to simultaneous permutation alone. Changing a single representative could only reverse the two red signs in its own generic row. The script tests all six such changes against all permutations of the matrix. None is equivalent. Thus **all signed high generic rows are invariant** under changes of high representatives.

The driver reruns the calculation with the argument `fixed`, requiring an alternate representative to have the same signed high row in step 2. It still allows the low and W labels to vary. The output lists 141 low extensions, each on a line beginning with `low`. There are seven generic rows of length seven, the marker `rows`, then all retained decorated ordinary profiles for this extension. Next come 33 ordinary high profiles, each with its row of hexadecimal edge masks in that order. Bit c−1 of such a digit permits the directed edge c. The last line records the final contact mask and matrix.

## Combining the two ends

Suppose **both** ends have six supports. We can normalize each end separately to the same matrix G displayed above, taking 3 to denote the blue value at either end. Reversing blue swaps the two ends, and red reversal can be absorbed by relabelling on either side. Fix the numbering henceforth. By signed invariance the numbering stays valid after replacing any one representative with another of the same support.

Run the following on the output of the fixed pass saved by the driver.

    python3 -B both.py < out

Only the standard library is used. The output is

    Paired tables 1620 after switches 6 after witnesses 3 after returns 0

### Two views of each entry

A low extension records three things.

1. A column of six labels from the high generic rows to that low probe.
2. A row of six labels from its generic samples to the high probes.
3. A list of permitted ordinary profiles on the seven positions.

For each of the six low probes choose an extension. Do the same for each of the six high probes with the roles reversed. On either side, a generic sample of one probe must occur in the list of ordinary profiles for each other probe, with the corresponding entry of G as its seventh label. Across sides the two views of any ordered label have to agree. For example the label from a high generic sample to a low probe occurs in part 1 of the low extension and part 2 of the corresponding high extension. These requirements give the 1,620 tables.

For each table form twelve generic rows of length twelve, in high then low order. An ordinary row consists of two of the 33 surviving six-position profiles. Keep it if all twelve projections occur in the lists in part 3.

### Replacing one probe

Fix a position j and group tables that agree away from row j, allowing changes of sign in column j only on rows hitting just j on that side. This is necessary because rows other than j come from unchanged probes. At a double hit both signs are fixed, since a sign switch would produce two distinct supports hit by a single sign. At a singleton hit we record only the fact of a hit when forming groups.

For each ordinary row x with a singleton at j, some table in the same group must allow x with just that sign switched. Indeed choose the other representative for the **ordinary point** x, keeping the remaining eleven probes fixed. The table in the group is allowed to depend on both x and j. Discard rows failing any such requirement. Require all twelve generic rows to remain and require any two distinct supports on one side to be distinguishable by some ordinary row. Six tables survive this single pass.

### The last six

Restore 3 for high blue and 4 for low blue. For each pair of remaining ordinary rows x,y allow a label c only when the ordered triangle with every column is legal. Remove a row if it lacks its required edge to some generic row. Remove an edge if a permitted two-leg request has no possible witness row, testing both labels towards the witness. Repeat until stable or a generic row disappears. Any actual witness has one of the retained ordinary rows, so a genuine representation would survive. Three tables remain.

In each table take high 0 and the first low j in red contact with it in either order. Pair those probes in that order and take a return middle W. Enumerate only the labels to W from the twelve generic rows. At a row, mark 3 forces a hit on low j, and mark 4 a hit on high 0. A red mark is opposite to every red hit on these two endpoints by the overlap argument in [the incidence proof](../eleven.md). For every ordered pair of generic rows the triangle with the middle must be legal. These requirements alone exclude all three tables.

Thus six supports at each end cannot occur if neither end supplies a fixed ordinary anchor. The case with five at one end has a separate calculation.
