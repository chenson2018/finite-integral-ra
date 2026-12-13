# A red triangle in ordered samples at each blue end

**Theorem.** In any nonempty representation of 79₈₃, fix either
direction of blue as <. There are high probes X,Y,Z such that

    [X,Y] = [Y,Z] = d,      [X,Z] = 3−d

for a red sign d. Here a probe is an ultrafilter on the ordinary points.
A high probe contains the points above or red to every member of F for
each finite test F. The bracket samples the left probe first and the
right probe second.

In particular there are arbitrarily high x for which there are
arbitrarily high y for which there are arbitrarily high z completing
the specified red triangle. The finite test for y may depend on x,
and the one for z may depend on x and y. One can even keep the same
three ultrafilters as the tests vary. The statement leaves the three
reverse ordered comparisons unspecified.

## Proof

Draw an arrow between high probes for each ordered red comparison.
Suppose there are no X,Y,Z with arrows X to Y, X to Z and Y to Z.

1. The [ordered comparison argument](strict/README.md) shows the
   underlying graph, forgetting the arrow directions, is bipartite.
   It excludes a directed three-cycle separately, then rules out a
   shortest odd cycle of length at least five.
2. The [full side argument](bipartite/weak.md) shows that in such a
   partition every probe on one side hits every probe on the other.
   It uses the cover by [three hitters](../three_hits/README.md) and
   allows missing comparisons throughout the reduction.
3. The [profile calculation](bipartite/README.md) rules this out.
   In particular the last step constructs two fixed probes by sampling
   at the opposite end and back. Their comparison labels distinguish
   two classes of probes that the initial calculation leaves possible.

This proves existence of all three arrows. The signs follow by sampling
X,Y,Z in that order and applying cyclicity to the red triangle.
For the nested assertion, choose x hitting Y and Z with the given signs,
then y with its prescribed labels to x and Z, then z with its two
prescribed labels. At each step the conditions hold on a member of the
corresponding ultrafilter.

## Verification

From the repository root, with Python 3.10 or later, assertions enabled,
`python-sat` and GNU C++17, run

    bash Solution/Theory/RA79/high_triangles/verify_ordered.sh

The script includes all computations for the [simultaneous
theorem](README.md) and the additional checks used here. Several steps
use solver answers directly. This is a computer-assisted argument
outside Lean. It imposes a necessary condition on any representation
and does not decide existence.
