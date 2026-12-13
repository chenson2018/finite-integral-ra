# Ordered comparisons without a fully ordered high triangle

Fix either end. An arrow X→Y denotes a red ordered entry [X,Y],
sampling X first. Suppose there are no high probes X,Y,Z with
X→Y, X→Z and Y→Z. We reduce the ordered hit graph to the bipartite
case. Here bipartite means the graph obtained by forgetting arrow
directions admits a proper two-colouring. Missing cross pairs and
one-way arrows are allowed.

The checks use Python 3.10 or later and `python-sat`. Run here

    python3 -B ordered_hits.py
    python3 -B reverse.py

The first program checks six exclusions using CaDiCaL 1.9.5.
The second uses Glucose 4.2. With python-sat 1.9.dev27 the two
checks took about 76 seconds together and used at most 245 MiB here.
CaDiCaL 1.9.5 also reproduced the second calculation.
These are finite computations outside
Lean, using the SAT solver answers directly. The proof also uses the
[reciprocal pentagon exclusion](../../high_cycles/README.md),
the [forward case](../forward/README.md), and, when all six active
types occur, the [transitive](../transitive/README.md),
[middle](../marks/README.md) and [cyclic](../cyclic/README.md)
checks with the hypotheses justified below.

## Sampling rules

Use the [probe and return conventions](../bipartite/README.md).
Labels 1,2 denote the two red signs and 3,4 denote < and >.
The support of a high probe H is the set of ordinary points x
with [x,H] red. The two endpoints of any ordered arrow cannot have
a common ordered hitter or target under our hypothesis. For a
joint red pair, obtained by a coupling with prescribed marginals,
this restriction need not hold. But a third probe sampled before
or after the joint pair must give legal triangle labels. All red
triangles are cyclic. When x < y and x hits H while y misses it,
[the tail lemma](../../TailForcing.lean) forces a sign d at y such
that every high target of y of sign d hits H. Every sign at every
ordinary point has a high and a low target by
[extreme sampling](../../Returns.lean).

One can see the tail rule and its signed version by taking a return
h < w < x from H to the fixed hitter x, with middle marginal W.
The mark [y,W] must be red. Indeed y < h < w excludes w < y,
and w < x < y excludes y < w. A red mark d forces all high targets
of y of that sign to have mark 4 and hence hit H, by
[aboveMiddle and aboveHits](../../MiddleColour.lean). For two
jointly red probes of sign d whose generic samples are in the
position of y, the marks are 3−d and d by cyclicity. This argument
only uses a fixed upper bound on W.

## Ordered comparison tests

Every high probe has an incoming ordered hit. Take a mixed return
from that probe by choosing a low target after a high sample. The
middle admits an ordinary upper bound by `boundedMiddle`, so some
high probe is above it by `someAboveMiddle` and hits the original
high probe by `aboveHits` in [MiddleColour](../../MiddleColour.lean).

The first checker takes finitely many root probes. The final tests
specify some of these as hitting every high probe. For each root P and sign d choose at each
ordinary x a high probe Y(x) seeing that sign from x. If P has any
ordered target of sign d, choose one such target and put Y(x) equal to
it on the generic set where this works. This choice among **all**
high probes is made before adding further columns.

Let Q(P,d) be the marginal obtained by sampling x from P then y
from Y(x). It is high and jointly red with P, of sign d. If P has
any ordered target of sign d, then [P,Q] is d. The dictionary
`L` records these Q. The list `W` here consists of the roots and
all these marginals.

Now for each P,d choose a generic ordinary x from P and put
T(P,d) equal to Y(x), adding it to the list. For each K in `W`,
the label from x to K equals [P,K], and [T,K]=[Q,K], by the
definition of the marginal. Also x sees T by d. These are finitely
many generic conditions. They need not hold for columns added after
`W`. In particular when P hits K and K hits T, both these ordered
entries have sign 3−d by the red triangle through x.

Take a return from T to x. Whenever P misses K in `W` and K misses
T, generic samples from K lie above x and miss T. Thus K sees the
return middle by a red sign, encoded by `at(K)`. Its high targets of
that sign hit T. Every ordered arrow between such K must have sign
compatible with both marks, as must every joint red pair P,Q among
the original list `W`. These are the last loops in `test`.

In the checker `r(i,j)` is an ordered hit and `e(i,j,d)` specifies
its sign. Set `u(i,j,d)` true when for a generic ordinary sample
from i, all its high targets of sign d hit j. Thus all ordered
targets of i of that sign hit j, as does Q(i,d) if present. If i
misses j but another row hits j and misses i, some sign works by
taking an ordinary sample from that row before i. In
`joint(i,j,d,C)`, the disjunction C exempts an ordered pair unless
the arrow of the stated sign exists. When C is empty the pair is
an extra joint pair, so only the signs of any common hit or common
target are prescribed by cyclicity. For either pair, when both
miss k and some root hits k but misses both, a return from k to
an ordinary sample of that root forces the two signs as above.

## No directed three-cycle

Consider the graph obtained by ignoring arrow directions. This graph
is triangle-free, since every triangle yields either a directed
three-cycle or a fully ordered triangle. If the graph is not bipartite,
take a shortest odd cycle of length n ≥ 5. It has no chord.

First suppose n ≥ 7. Two distinct cycle vertices with a common ordered
hitter have distance two on the cycle. Indeed the common hitter
provides a walk of length two between them. Following it back by the
odd arc of the cycle gives an odd closed walk. This contains an odd
cycle, so the odd arc must have length at least n−2. Thus the even arc
has length two.

Orient the numbering so there is an arrow 0→1 and write d for its
sign. Let S consist of all vertices outside 0,2,−2 modulo n that
are missed by 0. Vertex 1 misses every member of S by chordlessness.
For each k in S, an incoming hitter at k must miss 0 since k and
0 are not at distance two. Hence one of the two u entries towards k
at 0 must hold. It cannot be sign d because vertex 1 misses k.
Therefore, at a generic sample of probe 0, **each** high target of
sign 3−d hits every member of S simultaneously. At most two cycle
vertices have a common hitter, since no three vertices are pairwise
at distance two when n ≥ 7. As 0 has at most two outgoing arrows
on the cycle, n−5 ≤ |S| ≤ 2. This forces n = 7, in which case S
contains 3 and −3, which are adjacent, again impossible.

For n = 5, suppose there is an edge red in just one order, and number
it 0→1. Take an incoming hitter at 0 as root 5. The first test in
`ordered_hits.py` excludes this pattern, allowing either or both
directions for each of the other four edges. It imposes absence of
directed three-cycles on the entire list of probes. Thus all edges
are reciprocal, contradicting the
[reciprocal pentagon exclusion](../../high_cycles/README.md).
Consequently the ordered hit graph is bipartite.

## Directed three-cycle

Take a cycle G₀→G₁→G₂→G₀. The second test shows that no probe 3
is missed by all cycle vertices, using root 4 as an incoming hitter
at 3.
Thus give each probe input i when Gᵢ₋₁ hits it, a unique choice.

Now the cycle itself can be taken as the universal hitters. If X hits
Gᵢ, it hits every probe of input i. The third test checks this for
i=1, X=3, Y=4 of input i. This rule is therefore imposed on all
columns in the last three tests. They show that whenever X hits Y of
input i without hitting Gᵢ, then X has input i−1, X hits Gᵢ₊₁ and
Y hits Gᵢ₋₁. In particular the X,Y edge is reciprocal.

A row hitting Gⱼ has **output** j. The output is unique. It differs
from its input, by the diagonal miss. Rows missing all cycle vertices
are empty and called sinks. Rows with an output are called active.
Thus the possibilities are

| Type | Input | Output | Number in code |
|---|---|---|---|
| Fᵢ | i | i+1 | i |
| Rᵢ | i | i−1 | i+3 |
| Sᵢ | i | none | i+6 |

Every Fᵢ occurs, witnessed by Gᵢ. A row of output j hits all probes of
input j. Extra arrows can only run from Rᵢ to Rᵢ₊₁. If Rᵢ₋₁
also occurs, its probes and Rᵢ₊₁ probes are both hit by Rᵢ, yet
Rᵢ₋₁ hits Rᵢ₊₁, impossible. Write m for the number of nonempty
reverse types, rotating so they are R₀ through Rₘ₋₁. Only when
m = 2 is there a possible extra arrow, from R₀ to R₁. For m = 0
the [forward proof](../forward/README.md) finishes. We handle
m = 1,2,3 below.

## Active profiles in `reverse.py`

Let T consist of the active types, K of T and all three possible
sink types. For types t,a, `req(t,a)` means that t has output the
input of a. The weaker `can(t,a,m)` includes the possible extra
arrows. The test `common(t,a)` asks whether some active type can
hit both.

A profile records, at an ordinary point x, the nonempty set of
labels from x to all probes in each type in T. We allow each red
sign to be absent, since it might occur only at sinks. The same
finite profile is taken generically at any probe. The variables
`r(i,t,d)` record whether label d occurs at type t in this profile
of i. Two types related by a required arrow in either direction
cannot occur with the same red sign by cyclicity. This also applies
between a listed profile entry and an individual high target,
including a sink.

At an ordinary point x set `u(x,d,t)` true if some probe of type t
is hit by **all** high targets of x of sign d. At probes use the
generic truth value of this condition. It implies that some active
type carries sign d, because a high target of that sign exists and
sinks hit nothing. All active types carrying sign d must be able
to hit t. These two restrictions are `tail`. Any individual high
target of that sign is also required to have a type able to hit t.
Two true u entries in sign d require a possible common hitter.

The following tests are used both as clauses in `problem` and in
the profile tables.

* In `regular`, a generic sample from type t has a hit in each
  required type and a miss in each forbidden type by testing one
  fixed probe of each type. For a forbidden type a of input j
  different from the input of t, some sign gives u towards a.
  Indeed Gⱼ₋₁ hits any fixed probe of type a and misses the
  original probe. Take an ordinary point of Gⱼ₋₁ witnessing
  this, then apply the tail lemma above this point.
* For a red edge x,y of sign d, y must miss every high probe
  seen by x with sign d. Also x misses every probe seen by y with
  sign 3−d. Thus the corresponding profiles must allow those
  misses. For x < y, if x hits a probe of type t missed by y, at
  least one sign at y gives u towards t. A loss is certain when
  x hits all of type t and y misses some, or x hits some and y
  misses all. These are the conditions in `edge` and `pair`.
  They apply also to generic profiles of any ordered or coupled
  pair because they are valid at ordinary samples.

## Probes and returns

For each of the constructions below we use an ordinary point x
and one representative high probe of each active type. Each
primary probe has two conditional children, one for each sign.
To obtain a child, sample the parent, then sample a probe at the
opposite end in the specified signed neighbourhood of that
ordinary parent point. The child is the marginal of this second
sample. For every parent and child couple in a return h < w < l
between the high and low samples. The middle marginal has ordinary
bounds in both directions by
[boundedMiddle](../../MiddleColour.lean) and its dual. It cannot be
principal, since h < w with h high.

The variables `k` specify the type of each high probe, including any
high child. Variables `e` give a unique label from x or any probe
to each probe. In ordered sampling, high columns exclude 4 and low
columns exclude 3. Diagonal entries are blue by considering three
samples. Each high comparison obeys the row forms above, and each
label towards an active probe belongs to the appropriate profile
cell. All ordered triangles are legal, including repeated probes
with fresh samples. A coupled pair of specified label also gives
legal triangles with a sample before or after it. The program
checks this for the three pairs in each return. Joint labels from
different couplings need never be realised on one tuple.

For each middle W, mark 4 implies a hit to its high endpoint H.
There exists some high probe of mark 4 by
[someAboveMiddle](../../MiddleColour.lean), which therefore hits
H and also every high probe of mark 3 by blue triangle consistency.
Thus a high probe of mark 3 and H must admit a common hitter.
For an ordinary point with red mark d, all high targets of
sign d have mark 4, and all low targets of sign d have mark 3.
This uses `aboveMiddle` and its dual. In particular if H has active
type t the red mark forces u towards t. These rules pass to ordered
comparisons by generic sampling. They also apply to each conditional
child, even for the middle made from that very coupling. Indeed
the conditional target at the parent point has the forced mark,
and testing that ordered mark amounts to sampling W last, so the
marginal inherits it.

For a conditional high child the variables `local` give the generic
type of the **chosen probe** as the parent point varies. Use this
type for the parent's profile, same-sign and u restrictions. The
marginal child retains the output because output is tested by
ordered hits to three fixed probes Gⱼ, with those probes sampled
last. This includes the case of no output. The marginal may have
a different input, so the program gives it a separate type in K.

## Projecting and pruning ordinary profiles

In `initial`, take the representatives above and four additional
high probes of arbitrary active types as primaries. Choose them
to witness every occurrence of each label at x. Four additional
probes suffice. Each red sign occurs in at most one F cell and at
most one R cell because distinct F types are related by a required
arrow, as are distinct R types. So there are at most four red
occurrences in total. For each type take the representative to
witness a blue miss if possible, and otherwise to witness a red
sign. The clauses with `obs` enforce complete coverage of the
profile of x.

Each time the solver supplies a profile, retain it and its images
under reversing all red signs and, for m = 3, rotations of the
cycle. Block all these profiles and repeat until unsatisfiable.
This gives a finite list P including every real profile. The table
D bounds the possible labels on pairs of profiles by `edge`, and
G[t] bounds the possible profiles of samples from type t by
`regular`.

The functions `prune` and `rooted` use the
[ordinary and rooted witness tests](../transitive/README.md).
Each edge requires a witness of every legal triangle of diversity
labels. At every point all four diversity labels occur and every
entry in the profile has a witness in G of the indicated type.
In the rooted test fix one ordinary point of a proposed profile
and attach the label from it to every profile, using 0 at that
point. Repeat the tests with the additional triangle restrictions,
requiring witnesses from G to carry a label listed at the root for
their type. Failure at the root excludes its profile. Deletion of
a decorated profile excludes the corresponding edge from the root
profile globally. To save time the code performs a pass over roots
only when ordinary pruning leaves at most 75 profiles.

## Testing low targets

Now assume x sees a low probe L by sign 1. Take L, an arbitrary low
target of x in sign 2 and the representatives of the active types as
primaries. Whenever x misses some member of an active type, choose
the representative to be missed. There are no extra primaries here.
The SAT variables `f` assign surviving profiles to x and all probes.
Require all ordered and coupled pairs to respect D. Also impose
the previously derived bounds on profiles of low targets of each
sign for all ordered comparisons ending in a low probe.

For each high child H of L and each active representative Y add
the following test, implemented by `witness`. If [x,Y] = 3 and
[Y,H] is red of sign d, take a sample y from Y with its generic
profile, all the ordered labels towards the finitely many probes,
and x < y. Choose an ordinary z with labels 1 from x and d from y.
This is a legal mixed triangle and hence required. Give z a surviving
profile and labels towards all probes. Check D for x,z and y,z and
from z towards the probes, and impose triangles with x or y, ordered
pairs and coupled pairs. The labels from z towards active probes
must occur in its profile. Red middle marks give the high and low
target rules above and the profile restriction `tail` when the high
endpoint is active. Each witness is independent. When the premise
fails all its variables can be set false.

For each surviving candidate pair of profiles a,b for x,L, test
it by solver assumptions. The table `low[a,1]` retains b unless
the query is unsatisfiable. A per-query conflict budget can leave
pairs undecided, in which case they are retained. Reverse signs
to obtain the sign-2 table at the sign-reversed profile, and use rotations
when m = 3. These symmetries act on any realisation and all earlier
necessary conditions hold for every transformed realisation. Thus
the new bounds apply to any ordinary point with a low target of
the specified sign. They apply also to ordered labels to low
probes by taking a generic point first. Remove profiles without a
possible low target in each sign, rerun the witness tests and repeat
using the new bounds.

The numbers of profiles, starting with the initial projection, then
the first pruning pass and each further pass, were

| m | Projection | First pass | Subsequent passes |
|---|---|---|---|
| 1 | 67 | 31 | 0 |
| 2 | 118 | 115 | 65, 21, 0 |
| 3 | 99 | 90 | 72, 60, 54 |

The program fails if five rounds do not yield an empty table or the
six-type conclusion below.

## Six active types

When m = 3 the check verifies the two assertions below. In these
assertions we restrict profiles to active types throughout.

1. Every ordinary point has an active target of each sign.
2. For every active probe of input i and output j, its generic
   ordinary samples hit **every** active probe of input j and
   miss **every** other active probe. This is tested on the
   surviving profiles in G for its type.

Write ij for such an active type. There are no extra arrows. We
explain why the checks for six types in the simultaneous-triangle
proof now apply even with arbitrary sinks. We use only their
profile and return arguments, without invoking the hypothesis
that a high region has no actual red triangle.

For any return from an active probe of input k with ordinary
upper bound, an active probe of mark 4 has output k. A high probe
of mark 3 has input k because some high probe has mark 4, hence
is active and hits it. Thus for i,j different from each other
and k, all probes ij and ji have red marks. They hit each other
in both orders. Cyclicity forces the sign dᵢⱼ from ij to ji to be
constant, equal to the opposite of the mark at ij and to the mark
at ji. Such a return exists for every k by using a mixed return
from an active probe. This gives a tournament on the three inputs.

For a generic sample x of type ij, the label to **every** probe
of type ji is dᵢⱼ simultaneously. Indeed x has mark 3−dᵢⱼ at
the fixed return from k. Any target of that sign must have mark
4 and cannot have type ji. Assertion 2 excludes a blue label to
any ji. Assertion 1 now requires the other sign to occur towards
type jk. This is exactly the pair of allowed profiles in `high`
in the [transitive check](../transitive/README.md).

* For a transitive tournament the profile and edge restrictions
  there follow unchanged. The argument using a miss to an ij
  probe takes a return from an active probe and uses an opposite
  sign target of type jk, just established. In the blue edge test
  all active targets of the forced sign have the prescribed output.
  Every listed profile entry still has a witness among generic
  samples of its active type. Thus `transitive.py` excludes this
  case.
* For a cyclic tournament apply [the marks check](../marks/README.md)
  to active probes. In the bounds for a mixed middle of input i,
  the exclusion of red marks at type ai uses one active target
  in that sign, guaranteed by assertion 1 and of input i by
  assertion 2. The bounds on other types use the signs and
  generic profiles proved above. When the checker takes the
  two high children after a low probe, choose **active** conditional
  targets of each sign by assertion 1. Their marginals are active
  because output is preserved. The checker allows either marginal
  any active type and requires only the joint and ordered rules,
  including the conditional mark rule. Thus both signs of the
  mixed return give the marks table on active probes.
* Now [the cyclic check](../cyclic/README.md) applies using just
  active probes for every chosen high endpoint, every probe in
  the partial-colour rule, and every high target required by the
  profile. Its three fixed middles therefore give all the marks
  and restrictions used in `cyclic.py`, including the generic
  marks at each active type. Its witness calculation leaves no
  profiles either.

This excludes the directed cycle branch, completing the reduction.
