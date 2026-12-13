# A directed three-cycle with only forward rows is impossible

Choose either high end. Suppose the high probes fall into three
nonempty inputs, indexed modulo three. Each input i has at least one
**forward** probe. These hit exactly all probes of input i+1 in ordered
comparison. Allow any number of other probes which hit no high probe,
called sinks. We prove that this is impossible. No sign uniformity is
assumed. This is one possible configuration under the hypothesis of
no fully ordered high triangle.

Run `python3 -B check.py` with `python-sat`. The check takes about
one second. It uses two unsatisfiability answers from Glucose 4.2,
followed by a saturation check in Python.

Use the notation and mixed middle rules of the
[complete bipartite calculation](../bipartite/README.md).
Let Fᵢ denote just the forward probes of input i. The profile at
an ordinary point records in cell i the set of labels it has towards
Fᵢ. A given red sign occurs in at most one cell. Indeed probes of
distinct Fᵢ are red in one order, and their common same-sign neighbour
would give a forbidden triangle. We initially allow either sign to
occur in no cell, since all its high targets could be sinks.

For an ordinary edge of red sign d, a probe targeted by its first
endpoint in sign d must be missed by its second endpoint, and the
reverse condition holds as well. For x < y, if x hits a member of Fᵢ
missed by y, the tail lemma gives a sign at y whose high targets
hit that member. Such targets exist and can only belong to Fᵢ₋₁.
These are the checks in `edge`. The generic profile at Fᵢ has a hit
in cell i+1 and a miss in each other cell, by testing any fixed
probe in each class. This is the check in `regular`.

## Two exclusions

These two ordinary profiles are impossible, as are their rotations
and sign reversals.

| Profile | F₀ | F₁ | F₂ |
|---|---|---|---|
| 22 | 3 | 3 | 1,2,3 |
| 26 | 3 | 1,3 | 2,3 |

The checker uses one ordinary point and seven high probes. Take
one high probe from each Fᵢ and up to four additional highs to
witness every label in the cells containing red signs. Any unused
high is arbitrary in one of the three forward classes. From each
high take a low conditional target of each sign, and a mixed
middle for each such return.

Variables `k` assign the forward high classes. Variables `e` encode
labels to the probes, using ordered labels between probes. Variables
`f` assign ordinary profiles, taking the generic profile at probes.
The checks are the allowed edges between the assigned profiles,
the ordered comparisons of forward probes, ordered triangles,
and comparisons with a coupled pair before or after the pair as in
the complete bipartite calculation.

For the middle W of a return from Fᵢ, every high probe marked 4 hits
the high source, so belongs to Fᵢ₋₁. There is at least one such probe,
and it hits every high probe marked 3. This puts all forward probes
of mark 3 in Fᵢ. If x sees W with red sign d, all high targets of x
in sign d are marked 4. At least one exists, so the d entry at x
must occur in cell i−1. All low targets in sign d are marked 3.
As usual these conditions hold also with the first point sampled
generically and with the conditional targets chosen after it.

## No sinks and no remaining profiles

Suppose S is a sink of input i. For each j different from i, fix a
member of Fⱼ. A member of Fⱼ₋₁ hits it and misses S. Thus a suitable
ordinary point below generic samples from S triggers the tail lemma.
For each generic x from S there is a red sign at x whose high targets
all belong to Fⱼ₋₁. The two choices of j give distinct classes and
hence different signs. Since S misses every fixed forward probe,
generic x also misses at least one in each class. This gives
profile 26 up to rotation and red reversal, a contradiction.

Thus each sign occurs in some cell at every ordinary point. If all
cells allow a miss, the profile is 22 or 26 up to the same symmetries.
It follows that every point hits at least one entire forward class.
This leaves 21 profiles. Apply `prune` and `rooted` as in the
[complete bipartite calculation](../bipartite/README.md). Here there
may be several possible generic profiles for each Fᵢ. Every actual
point satisfies the witness and generic target conditions and hence
survives both deletions. The table empties, proving the claim.
