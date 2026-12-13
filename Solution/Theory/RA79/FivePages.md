# Why a finite page cover needs at least six edges

A page on an edge u → v consists of all z with v → z → u. We may
reverse all red arrows. The proof in [PageMinimum.lean](PageMinimum.lean)
and [PageCount.lean](PageCount.lean) allows repetitions in a cover.
It uses two immediate consequences of red cyclicity. Two points with
a common target are nonred, as are two points with a common source.
Here nonred includes equality.

## The local obstruction

Write S for the outgoing red neighbourhood of x. Each y distinct
from x and outside S receives an arrow from some z in S, by the
required red path x → z → y. A single page cannot cover S. For
x distinct from its tail, take z in S blue to the tail. If x is
the tail, no z in S can point back to x.

Suppose pages u → v and s → t cover S. Both meet S. Consequently
x is nonred to v and t by common targets, and x cannot point to u
or s by common sources ([TwoPages.lean](TwoPages.lean)).

**The tails must be red to each other.** Otherwise choose a common
target y of u,s, possible also for equal tails. It cannot be in S
since then it must point back to one of them. No z in S can point
to y since it is red to a tail pointing to y. Thus y = x.

If u = s, a point of S blue to u gives a contradiction. Otherwise
take u → w → s. We have w ≠ x since x does not point to s, and
w is nonred to x by common source u. Take x → z → w. On the first
page z and u have common target w, impossible. On the second page
z and w have common target s, also impossible.

**Neither red direction between the tails works.** Suppose u → s.
Then u → x. Indeed x ≠ u since x is nonred to v. If x,u were
nonred, their common target would belong to S, could not point back
to u, and could not point to s by common source u. The direction
x → u is already excluded.

Now x ≠ t by common source u for x,s and the edge s → t. Take
x → z → t. Necessarily z is on the first page, so z → u.
Choose a common target y of u,t, possible by their common source z.
Then y ≠ x since x,t are nonred, and y is nonred to x by common
source u. Take x → w → y. On the first page w and u have common
target y. On the second page w and y have common source t. Both
are impossible. Interchanging the pages rules out s → u.

This proves `PageCover.noTwo`.

## Counting the pages

Index the cover by F and write uᵢ → vᵢ for its edges. At every x,
at least three different pages meet its incoming neighbourhood.
For each of these indices uᵢ is nonred to x and vᵢ does not point
to x, by reversing the observation about S. Thus any set of indices
where uᵢ is red to x or vᵢ → x leaves at least three indices unused
(`Family.bound`).

On a nonempty base take any index i. At x = uᵢ choose one of the
three indices j different from i. The tails uᵢ,uⱼ are nonred.
Take a common target y. A page k containing y differs from i,j
since y points to uₖ. Apply the bound at y with the three indices
i,j,k. This gives **at least six** (`Family.six`).

## Consequences at equality

[PageEquality.lean](PageEquality.lean) proves the following deductions
from the bound. No point
receives from three tail indices, since the page containing it
would supply a fourth excluded index. If two tail indices coincide,
choose a third index with tail nonred to them, using the three
available indices at that tail. A common target would receive from
all three. Thus the six tails are distinct and dually so are the
six heads.

A common target of two tails has just one page. Its two incoming
tails and that page already exhaust the three excluded indices.
Only the head of that page can point to the target, since a head
and its own tail cannot have a common target. In particular two
different points shared by the tail and head sets must be red to
each other. Otherwise a common target would receive from two heads
as well as two tails. At most three points are shared, since a
red clique has size at most three. Existence of a six-page cover
remains open.

## Pages persisting at a blue end

[PageMatching.lean](PageMatching.lean) proves the matching claim.
Fix either blue orientation. Call a page
persistent if for every finite G it contains a point high over G,
meaning red to or above every member of G. For a finite cover, one
test F suffices to exclude every nonpersistent page from the region
high over F. Just take the union of their failing tests.

**At least three persistent edges can be chosen with distinct tails
and distinct heads.** The tail and head lists are allowed to overlap.
Use the bipartite graph of persistent edges, with one copy of the
base for tails and another for heads. If no two vertices cover
all edges, the bipartite matching theorem gives the claim. The Lean
proof checks this small matching argument directly.

In fact, for any two prescribed vertices there is a signed red
neighbourhood missing every page incident to either vertex.

* For two nonred tails, take a common predecessor x. Both signed
  neighbourhoods of x work. A point on either page has a common
  target with x. For two red tails u → s take the outgoing
  neighbourhood of u. Its points cannot point back to u, nor to s
  by common source u.
* For two heads reverse red.
* For a tail u and a head v red to each other, take the outgoing
  neighbourhood of u. Its points cannot point back to u or receive
  from v. Otherwise take a common predecessor x of u,v, also
  possible if they coincide. No outgoing neighbour of x can point
  to u by common target with x, or receive from v by common source x.

Every such neighbourhood contains an entire final segment high over
F by [`signedThreshold`](TailIteration.lean). This proves the matching
claim.

The remaining deductions are informal. If there are just three
persistent pages, each therefore
contains a final segment of a signed neighbourhood, by excluding
the other two tails.

There is a further restriction at equality. If two persistent tails
are nonred, at **every** common predecessor x the third page contains
all red neighbours of x sufficiently high over F. Both signed
neighbourhoods have final segments in this one independent set.
The dual applies to nonred heads. Thus either some x has independent
high red neighbours, or the three tails and the three heads each
form a red triangle. In the latter case, for tails u → s, the page
indexed by u contains final segments of the incoming neighbourhood
of u and the outgoing neighbourhood of s. In the first case the
other two tails are red to u and cannot share a predecessor with it.
In the second case a successor of s can point neither back to s nor
to the successor of s in the triangle.

In particular, in a six-page cover either some page persists at both
ends or the two ends give disjoint triples, each subject to these
restrictions.

## A seven-page construction for a weaker witness table

This informal example isolates a difficulty with the finite-cover
approach. Retain the triangle laws and all witness requirements
except that a red pair need admit a two-step forward blue path in
only one of the two directions. Seven pages suffice in this weakened
problem, even with red chromatic number six.

Take fourteen points uᵢ,vᵢ with indices modulo seven. Use just the
following red arrows among them.

    uᵢ → vᵢ      uᵢ → uᵢ₊₁      vᵢ → vᵢ₊₁      vᵢ₊₁ → uᵢ

Every red triangle cycles. Each uᵢ completes the page of index i+1
and each vᵢ completes that of index i−1, where page i uses uᵢ → vᵢ.
Give uᵢ the ith colour in the cyclic word 1231234, and vᵢ the next
colour. Positions at distance one or two have different colours.
Call an index touched by a point if it equals or is red to either
endpoint of that index. Each original vertex touches three indices
and has four red neighbours among the original vertices.

To require six colours, append a finite triangle-free graph of
chromatic number six, for instance by applying the Mycielski
construction four times to an edge. Orient its edges arbitrarily.
Assign its six colour classes to the first six pages in order and
give them colours 3,1,2,4,5,6 respectively. Make each vertex complete
its assigned page with no further contacts to the original vertices.
The chosen colour avoids both endpoints. Any triangle involving two
appended vertices and an original vertex would require adjacent
vertices of the same class, so all red triangles still cycle.

Maintain a linear order and orient every nonred pair along it.
For a legal witness request on at most two points choose a page
whose index neither point touches. Such a page exists since each
point touches at most three indices. Add a fresh point with the
requested contacts, make it complete that page and add no further
red edges. The new point touches at most three indices and has at
most four old red neighbours. The colouring extends, and the only
possible new red triangles are the prescribed triangle and the
page triangle. Insert the point in the order to satisfy the blue
comparisons. The only obstruction would be a blue path against the
order, illegal over a blue pair and omitted over a red pair. Use the
existing endpoints for equality requests. Serving all requests in
successive finite stages gives a countable example.

No reorientation of this red graph could solve the full problem.
In a full representation, take h high over a finite sample, then
l low over it and red to h. A required path h < w < l forces
every sampled point blue to both extremes to be red to w, by the
blue square through that point. Thus three red neighbourhoods cover
the sample. In the example three vertices see at most twelve of
the fourteen original vertices in red. This is why the missing
direction of blue witnesses matters for this construction.
