# One sign on all crossings at an unpaired probe

An unpaired probe has no reciprocal partner at the opposite end.
A crossing from H to L means that the ordered comparison [H,L]
is red and H,L are at opposite ends.

**At each unpaired probe H there is a sign d such that every
crossing sent or received by H has sign d. For every conditional
companion N in sign −d at the opposite end, H misses N. Every
conditional companion in sign d receives an ordered hit in sign d.**

It suffices to exclude two outgoing signs. Indeed H sends a
crossing by the [hit theorem](hit.md), and any incoming crossing
must have the same sign as an outgoing one by the
[two-step theorem](../parallel/turns.md). All crossings incident
with H are one-way. Thus a companion in the other sign must be
missed by the [mismatch theorem](mismatch.md), and the hit
theorem gives the conclusion for sign d.

## Excluding two outgoing signs

Take H high, [H,L] positive and [H,N] negative with L,N low.
Use the following initial columns in order.

    H   L W   N V   A D   B E   C F   J G   P S   Q T   R U

After H these are pairs consisting of an opposite-end conditional
companion and its mixed return middle. L and N themselves serve
as constant choices at generic samples of H. Take A,B at L in
signs +,− respectively and C,J at N in signs +,− respectively.
Then take P at A in sign +, Q at B in sign +, and R at C in sign −.

Now make three ordinary choices using the [late sampling rule](hit.md).

1. Choose x in H with its generic row to the nineteen initial columns.
2. Choose y in L receiving + from x and with its generic row to
   the initial columns. Retain at y the actual high target and
   middle for B,E as columns 19,20. Require the two probes to
   agree with B,E respectively on all nineteen initial columns.
3. Choose z in N receiving − from x and with its generic row to
   all twenty-one columns so far. Retain at z the two actual high
   targets and middles for C,F and J,G as columns 21 through 24.
   Require all four probes to agree with their marginals on the
   preceding twenty-one columns.

These requirements are simultaneous by finite intersection at
each step. In particular the targets at z must compare to the
two columns retained at y. The earlier rows acquire no prescribed
comparisons to the new columns beyond the actual choices. Each
new target K and its middle M have joint K < M, with M below the
corresponding ordinary point. The new middles are nonprincipal
since they lie jointly above high samples.

Use [the usual sampling rules](../parallel/turns.md) without
overlap on all columns, with the return-sign rule at the nine
initial middles only. Exclude every low column being reciprocal
with H. Check the two ordinary edges from x against all columns.
For each tuple (i,j,a,b) in `witnesses`, sample the joint blue
side i,j with its generic comparisons to all columns and take
an ordinary witness receiving a,b from those samples.

The [checker](unpaired_sign.py) rebuilds these clauses and
verifies the [certificate](unpaired_sign.json) by
[unit propagation](../matching/octahedron.py). Running
`python3 -B unpaired_sign.py` with standard Python gives the
generated, retained and extra clause counts.

    228413 2704 1542
