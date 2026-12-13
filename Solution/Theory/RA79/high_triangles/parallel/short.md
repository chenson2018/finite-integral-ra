# A connected reduced graph cannot have a longest path on five to eight vertices

By the [forest theorem](nosquare.md) we can work with a tree if
the reduced crossing graph is connected. Suppose a longest path has
n vertices, 5 ≤ n ≤ 8. Number them from 0 to n−1, starting with a
high class by exchanging ends if necessary.

By the [leaf restrictions](forest.md) there can only be an extra leaf
when n is 7 or 8, and then at most one. Reverse the numbering and
exchange ends as needed to put any extra leaf at vertex 3. The
[sign rule at a leaf](../rectangle/leaves.md) gives fixed joint
signs along 1,2,3. Reverse red so both steps are positive. The
same rule gives a constant sign along n−4,n−3,n−2. For n ≤ 6 it
is positive by overlap, and for n ≥ 7 we test both signs. No
assumption on any other sign is needed.

## Profiles and missing crossings

For each ordinary point x form its [profile](../rectangle/hexfinish.md),
the list of nonempty sets of labels Xᵢ to probes in class i. The
available labels are the two red signs and the blue direction for
that end, < for high and > for low. Each red sign occurs at each
end by [extreme neighbours](../../Returns.lean). If x hits probes
in two adjacent classes in red then the signs must be opposite.
Where the sign from i to j is fixed, the sign from x to i must
also be that sign, by cyclicity.

Suppose x has a blue label to a high probe H of class i and a low
probe L of class j, where i,j are adjacent. Choose a separator S of
H and L. The mark of x at S is red. Sampling H then S after x
excludes > by [x,H] = [H,S] = <. Sampling L then S after x
excludes < by [x,L] = [L,S] = >. Write d for this red mark.

Every high probe P with label d from x has mark > at S by the
[return-sign rule](../rectangle/repeated.md#signs-at-a-middle).
So [P,H] is red, since otherwise P < H < S < P. Thus P belongs
to a class with neighbourhood incomparable to that of i by
[independence](../rectangle/blocks.md). Dually all low targets
of sign d have neighbourhood incomparable to that of j. In
particular, if both signs already occur among classes comparable
to i or j, this pair of blue labels is impossible. This test also
applies to partially specified profiles.

## End profiles and witnesses

Each probe chooses one of the finitely many profiles of ordinary
points, called its generic profile here. At a probe of class k
we impose the following necessary conditions.

* At any class comparable to k the profile includes the blue label.
  In fact the ordered comparison to any fixed probe there is blue.
* At an opposite-end class j the blue label occurs exactly when
  j is not adjacent to k. If the sign is fixed on this edge
  then that sign is the sole label.

For the second assertion, a label to *some* probe of j at each
generic sample can vary with the sample. Choose such a target
conditionally. Its marginal is still in j, since the classes are
given by finitely many ordinary sets by the
[rectangle decomposition](../rectangle/blocks.md). This gives a
joint comparison of the prescribed label, proving the assertion
by [reciprocity](../rectangle/reciprocity.md) and the joint sign
restrictions. Every class has a generic profile.

As in the [six-cycle calculation](../rectangle/hexfinish.md), keep
only comparisons of profiles that allow each label in each
coordinate at either point to be matched by a compatible label at
the other point. For each legal pair of witness labels on a
retained comparison require a third profile with both comparisons
still available. Also require for every label d in Xⱼ a comparison
in direction d from X to some surviving generic candidate for j.
Indeed choose any probe realizing that label at x and then sample
an ordinary point of its generic profile. Delete a profile failing
this requirement, together with all comparisons involving it.

These deletions preserve every realized profile and comparison,
even when applied one at a time. In every case some class loses
all candidates for its generic profile.

## Verification

Run `python3 -B short.py` here with standard Python. The
[checker](short.py) represents sets of profiles by bit masks. With
labels a,b from x,y to a witness z, a profile reachable from x
by a can reach y by the reverse of b. For each a,b the loop
subtracts all such reachable profiles of y from the set needing
a witness. It then deletes the remaining comparisons requiring
this witness. Each line gives n, presence of an extra leaf,
the second sign, and the successive counts of profiles until
some end class has no candidates.

    5 0 1 8
    6 0 1 41 25 0
    7 0 1 239 147 0
    7 0 -1 190
    7 1 1 552 109 0
    7 1 -1 480
    8 0 1 1314 839 257
    8 0 -1 1169 371 14
    8 1 1 3149 1869 658
    8 1 -1 2992 1274 309
