# One six-vertex path and two isolated edges

Suppose the entire [reduced graph](blocks.md) consists of the path
0 through 5 and the isolated edges 6,7 and 8,9. Use even indices for
high classes and odd for low. A bracket [P,Q] means the label in
ordered sampling, P first. Write Bᵢ for the blue label to the end of
class i, with < encoded by 2 and > by −2. Reverse red to make
[2,1] positive, independently of representatives by [leaves.md](leaves.md).
We derive a contradiction.

## Fixed separators

Fix separators S,T of the isolated edges in order. A separator is
a free probe marked < by a high endpoint and > by a low endpoint.
The mark at S of **every** member of classes 6 and 7 is its own
blue label Bᵢ, and similarly at T for 8 and 9, by
[complete.md](complete.md). Thus we may vary all representatives
below with S,T unchanged. At either separator a probe on a different
component cannot have its own blue label, since it would then hit
the opposite endpoint.

The two entries [S,T],[T,S] cannot both be <. Otherwise every high
probe H of class 6 has red mark at T. Indeed [H,T] cannot be > by
sampling H,S,T. Every low probe L of class 7 also has red mark at T,
since [L,T] cannot be < by sampling L,T,S. Now take a conditional
low companion of H in the sign [H,T]. It belongs to 7 and has mark <
at T by the [return-sign rule](repeated.md#signs-at-a-middle), a
contradiction. The dual excludes two > entries.

We may exchange the isolated edges. We may also reverse both colours
and reverse the path numbering, then exchange the two vertices in
each isolated edge. This retains the normalization since [3,4] is
negative by the leaf theorem. These operations swap the two entries
or negate them both. Five cases remain, written in [S,T],[T,S] order.

    ++   +-   +<   +>   <>

## Two finite tests

The [checker](six_two.py) first proves an ordered label table.
Take one arbitrary probe of each class. Append separators on the five
path edges in path order, followed by S,T, giving columns 10 through
16. Use the [sampling rules](../parallel/turns.md) without overlap.
Prescribe both endpoint marks, so both blue sides are available
jointly. Include ordinary witnesses receiving any two red signs
on these blue sides and on missing crossings between representatives.
No row can hit both endpoints of a terminal path edge or of an isolated
edge, by [leaves.md](leaves.md) and [complete.md](complete.md).
Use the mixed graph and [independence](blocks.md) for comparable
classes at the same end, including equal classes.

For each orientation of the path take its first four vertices i,j,k,l.
As in [the two-path test](../parallel/sixes.md), the following rules
apply to arbitrary representatives.

* For d = [k,j], we have [j,k] = [k,l] = −d and [l,k] = [j,l] = d.
* At a separator of j,k, every member of i,j has its own blue mark.
  This also holds at the separator of i,j.
* At the separator of k,l, every member of j has mark Bₖ by the
  degree-two leaf argument. Every member of i has a red mark there.
  Indeed Bᵢ would force a hit on l and −Bᵢ a hit on k.

Deny the table in `labels` by requiring one entry outside the listed
sets. A conflict proves the table for all ordered choices. In
particular [1,5] and [4,0] are red. For distinct probes of the same
class the diagonal bound follows from independence.

Next take an arbitrary ordinary point x. Append four columns for
actual targets of x, one of each sign at each end, available by
[extreme neighbours](../../Returns.lean). Give each a class at its
end. Use the table for all ordered labels between these targets and
representatives, including between two targets. Impose the same
terminal and isolated edge prohibitions on every row, and the
universal mark restrictions above on targets according to class.

Include one row for x, then witness rows for each of the first
17 probes P and red signs a,b. At a sample p of P require a witness
z with x to z labelled a and p to z labelled b **only when**
([x,P],b,a) is legal. The clause prefix `guard` disables the demand
otherwise. For a legal demand use the resulting marginal of z as
a row, sampling each column later. An unused row may repeat x.

For each of the five cases the certificate supplies a list of words
of length twelve. A word records the labels from x to the ten
representatives and then to S,T. Exclude every listed word and check
the conflict. Hence every possible word occurs on the list. The
five path separators here may depend on the chosen representatives.

## Ordinary profiles

For any x take the sets Xᵢ of all labels from x to class i, followed
by its individual marks at S,T. **Every** choice of one label per
set must give a listed word with these same two marks. Indeed select
the ten representatives realizing the ten choices independently,
keeping S,T fixed. The checker requires this condition on every prefix
during enumeration. Both signs occur at both ends.

Use the [missing-crossing test](../parallel/short.md). If x can miss
both endpoints at an edge, choose probes it misses there. Its mark
at their separator must be red. Every target of that sign has blue
mark opposite to its end, hence hits the chosen endpoint at its own
end. Its class must therefore be incomparable to that endpoint's
class. Thus the two signs cannot both occur among classes comparable
to either endpoint.

Now fix two further separators on edges 1,2 and 4,3. These choices
are independent of the path separators used in the word test. With
i,j,k,l as above consider the mark of x at this separator of j,k.

* Mark Bᵢ forces hits on every member of j.
* Mark Bⱼ forces hits on every member of i and the selected member
  of k. Hence Xₖ must contain a red sign.
* A red mark d excludes targets in sign d throughout i,j,k. Such a
  target would need the opposite blue mark. In k this would force a
  red hit on the chosen member of k despite independence.

Treat all four marks as singleton coordinates. For a generic sample
of a probe of class p every label set Xᵢ contains some label allowed
at [p,i], by fixing one probe of class i before taking the sample.
Require the full set to be blue for comparable classes and missing
crossings, and red for partner classes, with the prescribed sign on
internal path edges. These restrictions hold for joint comparisons.
If an exceptional label occurred generically, choosing a probe of
class i conditionally at each such sample would give a contrary
joint comparison. Its marginal stays in i by the finite
[clopen table](reciprocity.md). For the four marks impose only the
blue marks prescribed throughout the indicated classes.

Apply the [ordinary comparison and elimination tests](../parallel/sixes.md).
A comparison requires mutual compatibility of the two sets in every
coordinate. For every label d in Xᵢ require a comparison in d to
some remaining generic candidate for class i. For red d it must have
mark −Bᵢ wherever x has mark d, by taking the particular target probe
before sampling it and using the return-sign rule. Once stable,
delete comparisons lacking ordinary witnesses for legal triangle
demands, and repeat. These operations preserve all realized profiles
and comparisons. In every case some class loses every candidate,
which is impossible.

## Reproduction

Run `python3 -B six_two.py` here. The first four numbers on each
line count generated clauses, retained clauses, deductions checked
in the [certificate](six_two.json.gz), and listed words. Subsequent
numbers count surviving ordinary profiles, stopping as soon as one
class has no generic profile.

    table 390268 2400 1557 0
    ++ 893756 3483 2493 0 0
    +- 894158 13469 13852 402 1551 1031 1017 1017 504 250 150 147 108
    +< 893801 4875 3875 45 146
    +> 893936 7828 7645 180 724 278 264 264 80 48
    <> 894106 11351 11445 350 1391 743 743 328 276 218 211 211 59
