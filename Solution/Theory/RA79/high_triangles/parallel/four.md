# Four components cannot supply all signed targets

Assume all reciprocal crossings have the same red sign in both
orders. **No four nontrivial reciprocal components suffice to give
every ordinary point targets of both signs at both ends.**

Use the component and mark arguments from [three.md](three.md)
for a list of four components instead of three. In particular, for
a generic sample of each listed high probe, there are low targets
of both signs in its own component, and dually. That proof uses
only the finite list, the hypothesis on targets, and the
[component results](README.md). We do not assume that every
ordinary point has a mixed index.

Run the following here with GNU C++17. The code uses the bit set
iteration functions in libstdc++.

    g++ -std=c++17 -O3 -march=native four.cpp -o /tmp/ra79-four
    /tmp/ra79-four

The output is

    560960 5968 2639 667 921

The first four numbers count middle matrices before symmetry
reduction, after symmetry reduction, after the pair test, and after
the initial profile elimination. The last counts calls to the
branching search including the initial calls. An unresolved branch
would throw an exception.

## Middle matrices

Here 1 and 2 are the two red signs, and 3 and 4 denote < and >
respectively. Label the high end by 3 and the low end by 4. Fix
one return middle Wᵢ per component as before. Enumerate all
off-diagonal comparisons wᵢⱼ = [Wᵢ,Wⱼ]. Test the ordered triangles
on all permutations of every triple. The indices of
the four components range from 0 through 3.

For i distinct from j the two entries wᵢⱼ,wⱼᵢ cannot equal the
same blue label. For example, if both are 3, then a high member
of i, marked 3 at Wᵢ, cannot be marked 4 at Wⱼ by sampling Wᵢ
then Wⱼ. Nor can it have mark 3 at Wⱼ by the component test.
Dually a low member of i cannot have mark 3 at Wⱼ by sampling
Wⱼ then Wᵢ, or mark 4 by the component test. Both marks at Wⱼ
would therefore be red. This contradicts the parallel pair at i
by sampling Wⱼ after both orders of the pair. Reverse blue for
the other case.

Keep only the lexicographically least matrix in each orbit under
simultaneous permutation of indices and independent red and blue
reversals. For each i, `possible_pair` requires mark rows for a
high and a low probe of component i. Their own marks are 3 and 4.
At each other index the possible pairs are (4,3), (1,3), (2,3),
(4,1), (4,2) by the argument above. The test `fits` takes the
sample carrying a mark row first, before two different middles.

## Four targets

At each ordinary point choose four targets in the list, in the
order high 1, high 2, low 1, low 2. Record their component indices
as the tuple q and the ordinary marks as x. The indices in the
first two positions are disjoint from those in the last two since
a point cannot hit both sides of a component. At the index chosen
for end b and sign d, the mark differs from b and from d by the
target rules of [three.md](three.md).

If two indices at one end agree, the point is mixed there. Choose
one such index m, or set m to −1 when neither pair of indices
agrees. Choose the targets and m so that at a generic sample of
each listed end probe, the two targets at the opposite end are
in its own component and m is its component index. As in
[three.md](three.md), first separate the high and low regions
by one common finite test. At a high point with just one mark 3,
if the two low targets can be chosen in the component of this
mark, do so and give this index priority. Do the dual on the low
region. All remaining choices are arbitrary.

A profile records x, q and m. There are at most 1536 profiles
before imposing `fits`. If all four indices differ there are 24
tuples with at most 16 mark choices each. If just one pair agrees
there are 48 tuples and at most 16 mark choices, since the repeated
coordinate has a forced blue mark. If both pairs agree there are
12 tuples, 16 mark choices and two choices of m. The implementation
checks the bound.

## Tests

As in [three.md](three.md), `S` holds the ordinary profiles,
`mid` the possible profiles of each middle, and `E` the sets of
possible end profiles for the eight classes. A middle profile has
the prescribed off-diagonal marks and a blue diagonal mark. An end
profile of component i at end b has m = i, mark b there and no
other mark b.

* `edge` starts with the ordinary comparisons admitted by `permit`.
  Check every triangle with a middle sampled last and exclude a red
  edge within a common mark at either mixed index. Also, for a red
  edge X to Y of sign d, check all the targets recorded at X.
  If Y has the opposite blue mark to the end of a recorded target
  at its index, then Y hits that target. The sign from X to it
  must therefore be opposite d. Apply the same rule at Y.
* `T` restricts comparisons to end profiles by `target`. This uses
  the ordered rules from [three.md](three.md) and the prohibition
  on hitting both sides of a component, now also applied to q.
  No label to one particular probe is inferred from a hit on
  another member of the same class.
* `flag` checks prescribed comparisons between end profiles, using
  both red directions for opposite ends of the same component.
  `incompatible` detects absence of any possible ordered comparison
  with the second profile as the end probe.
* For each ordinary profile `viable` requires the prescribed mark to
  a profile of each middle, an ordered comparison to a possible
  profile of every end class and the four required targets.
  Additionally take the two chosen targets at the same end when
  their indices differ. From the first target to the second,
  ordered red would have to be sign 1 by sampling these targets
  after the ordinary point. In reverse order red would have to
  be sign 2. Require a single pair of target profiles allowing
  both orders. This uses only the two targets chosen at one
  ordinary point.

## Elimination and branching

Every ordinary profile must satisfy `viable`. Every possible
end profile must have compatible profiles in every end class.
Require compatibility also with each profile already forced
to occur at its end, including the last remaining candidate of
any class. Remove failures until stable. As in the three-component
test, the second pass also deletes an ordinary comparison when
some legal triangle on it has no possible ordinary witness.
The two bit sets in the witness test give the possible third
profiles from each endpoint. A deleted edge loses its converse
as well, and ordered comparisons must still be ordinary possibilities.

Branch first on whether a possible end profile occurs. If it does,
require the comparisons to it at every remaining ordinary profile.
If it does not, remove it from its end class. For a middle profile
branch instead on fixing the chosen middle to that profile or
deleting the option. In both cases the score only orders the search.
The backup saves the ordinary and end sets, middle options and
ordinary comparisons, from which `T` is regenerated. A branch
without a scored conflict would conservatively retain the case.
All branches close.
