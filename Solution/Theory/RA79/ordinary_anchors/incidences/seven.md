# Excluding seven high classes

Assume neither end has an ordinary fixed anchor as in the preceding results. By the [eight-class exclusion](eight.md) both ends have at most seven unsigned classes. Suppose there are seven high classes. The computation uses the incidence graphs, splitter constraints and path constraints of the eight-class check, followed by two further tests on the generic rows.

## Reproduction

Use the graph generator in this directory. Compile in GNU C++17 with assertions enabled.

    g++ -std=c++17 -Wall -Wextra -O3 incidence.cpp -o incidence
    python3 -B graphs.py 7 | ./incidence 7

The output after about eleven seconds here was

    1730 801 0 1469189 3271 0

These counts have the same meaning as in the eight-class test. Of 1,730 input graphs, 801 pass the initial filtering. Across these graphs 1,469,189 fixed choices of the incident vectors pass the splitter test, and 3,271 of those pass the path test. No complete assignment survives. The same program supports the earlier check with both arguments 8. Both the seven-class and six-class runs use the two further tests below.

## Consistent signs

At the final stage, the low target sets N(a) are given, the sets B_hk have been fixed for all incidences h,k, and the high target sets P(a) are assigned successively. Give each generic row G_a one sign variable for its first high target, with the opposite sign at the second target if present. Use another variable for its low targets in the same way. A fixed middle W_hk must be red at G_a if a is outside B_hk and B_hk is not contained in P(a), since these exclude marks 3 and 4 respectively. Give each such forced red label its own sign variable.

For every i in P(a) there is a red edge from a sample of G_a to a sample of G_i, with the sign from G_a to high i. Whenever both rows hit a common high, low or forced red middle column, these labels and the red edge must form a cyclic triangle. In addition a forced red middle mark at G_a is opposite to any red label there to either of the two endpoint columns of the return, by the overlap lemma. All these are equalities or opposite-sign constraints. The checker joins the required equalities and their negations in a disjoint-set structure, rejecting an equality that identifies a variable with its opposite. The cases of the last search are pruned as soon as already-assigned rows are contradictory.

## Alternate representatives

Suppose P(a)={i}. Fix an ordinary sample x of G_a with all the specified marks. As x has high singleton i, there is another representative of class i reversing the red sign at x. Consider its generic row on the **original** columns, with high targets p and low targets l. The row misses high i since both representatives have the same unsigned support and the new one has blue self-label. The low target set l may use classes omitted in the incidence graph. Enumerate all one- or two-element sets among seven possible low positions, using the unused positions for any such classes.

Every fixed support hit by both x and the original generic row G_i must be missed by the new generic row. Otherwise it would contain x and red contacts of both signs at x by sampling the two representatives after x. In particular l is disjoint from N(a) intersected with N(i). For every W_hk forced red at both G_a and G_i the new row must have mark 3 or 4. Mark 4 requires B_hk contained in p, as for every ordinary point. Mark 3 requires k in l. It also implies that adjoining i to B_hk gives size at most two. Indeed, take an ordinary z with mark 4 at W_hk. It already hits every high class in B_hk. Since the alternate high sample has mark 3, the blue cut forces z to hit that high class i as well. This argument concerns the same fixed middle throughout.

Finally check red edge compatibility with every other generic row G_j. When p contains j, sample the new representative first, then high j. When P(j) contains i, sample high j first, then the new representative of class i. In either case there is a red edge between the two profiles, so the red overlap restrictions on both ends apply. When the high target set P(j) has not yet been assigned, use only the available information. The search only requires one possible pair p,l for each individual change of representative. It does not require the alternate choices for different x to coexist.

The absence of any surviving assignment excludes seven high classes. Exchanging the ends gives the bound of six on each side.
