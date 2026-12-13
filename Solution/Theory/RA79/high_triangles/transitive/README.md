# Exclusion of transitive signs when all six high types occur

Run `python3 -B transitive.py` in this directory with Python 3.10 or later.
The expected output is

    63 23
    0

Only the standard library is used.

## Hypotheses and signs

Fix either end and write 3 for the chosen blue direction < and 4 for
its reverse. Suppose some high region contains no triangle of red edges
and there is a directed cycle of three ordered high hits. We use the
following results of [the ordered checks](../ordered/combined.md) and
[the uniformity argument](../uniform.md).

* High probes have colours 0, 1, 2. A high probe of type ij belongs to
  colour i and hits exactly the high probes of colour j, where i ≠ j.
  All high probes have a type.
* For every ordinary x in a fixed high region V, the probes it hits
  form one entire colour. Call that colour the target of x.
* Each colour is open and closed on the space of high probes. Each
  type is also open and closed, because the target is determined by
  hitting a fixed representative of the colour. In particular, a
  marginal formed by mixing probes all of one type remains of that
  type. To see this, every set in the mixed ultrafilter belongs to at
  least one of the probes being mixed, and this applies also to every
  finite intersection.

Here we assume **all six types occur**. Each ordinary point has a high
probe in each signed red neighbourhood by [extreme](../../Returns.lean).
The same is true at the opposite end.

We recall how the signs used below can be obtained. Write m(X) for the
ordered label to a return middle W, sampling X first. For any high P of
colour i and any ordinary q hitting P, sample h from P and choose a
return h < w < q. Write W for the marginal of w. The middle is bounded
above, and [the middle lemmas](../../MiddleColour.lean) give the following
rules, also valid for a return with a different fixed upper bound.

1. A high probe of mark 4 hits P. There exists such a probe.
2. A high probe of mark 3 belongs to colour i. Indeed the probe from
   rule 1 hits every mark 3 probe by blue triangle consistency, and
   all its hits have the colour of P.
3. If an ordinary x has red mark s, every high probe in its signed
   s-neighbourhood has mark 4. If a high X has red mark s, each of
   its ordered red targets of sign s has mark 4, by the same rule on
   a generic ordinary sample.

The labels above are diversity labels. A return middle cannot be
principal, since h is high and h < w. It is bounded above, so a high
sample followed by the middle cannot give equality either.

For distinct i,j,k choose one such middle at colour k. Every probe X
of type ij and every probe Y of type ji has a red mark by rules 1 and 2.
Each ordered entry from X to Y is red and thus its sign is the opposite
of m(X) and equal to m(Y), by cyclicity. This holds for every choice
of X,Y. Hence the sign dᵢⱼ is constant, dⱼᵢ = 3−dᵢⱼ, and any joint red
edge between these types, sampled X to Y, has that sign as well. For
the last assertion sample the joint pair first and then W. In particular
at **any** middle from colour k the mark of every ij is 3−dᵢⱼ.

The signs form a tournament on the three indices. In this check the
tournament is transitive. Rename the indices so that dᵢⱼ is 1 exactly
when i < j in the usual numerical order. We assume no fixed sign for
an ordered entry of type ij to type jk.

## Profiles of ordinary points

For every ordinary point x let p[i,j] be the set of labels from x to
all high probes of type ij. Each set is a nonempty subset of {1,2,3}.
When we say x misses a probe, its label to the probe is 3. In particular,
p[i,j] may contain both red signs and the blue label.

For a generic ordinary x from a high probe X of type ij, its profile is
one of the two choices in `high(i,j,mixed)`. The only red entries are
to the two types ji and jk, with no blue in either, by uniformity on V.
To every probe of type ji the sign is dᵢⱼ, simultaneously. Otherwise,
for generic x choose a probe of type ji seeing the wrong sign from x.
Sample x and then sample that probe. The second marginal remains of
type ji, giving a joint pair of the wrong sign. Finally both signs must
occur at x, so p[j,k] contains 3−dᵢⱼ and may contain dᵢⱼ as well.

The test `possible` uses three restrictions.

* Both signs occur somewhere in the profile.
* If x hits a probe X of type ij with sign s and a probe Y of type
  ji or jk, the sign to Y is opposite to s. Indeed sample x, X, Y in
  order and apply cyclicity. If Y has type ji then s = dᵢⱼ.
* Suppose x hits some P of colour i and misses X of type ij. Then
  dᵢⱼ = dⱼₖ. To prove this choose a return from P bounded above by x.
  A generic sample y from X satisfies x < y and misses P. Its mark is
  red, since y < h < w < x < y would otherwise give a blue square
  whose y,w diagonal would be blue. Explicitly y < h < w rules out
  w < y, and w < x < y rules out y < w. Thus X has a red mark.
  It must be dᵢⱼ, since the opposite sign occurs at y to probes of
  type jk, which do not hit P and so cannot have mark 4. Any Y of
  type jk has mark 3−dⱼₖ by the reciprocal argument above. As X hits
  Y their red marks must be opposite, proving the equality.

For two profiles p,q, `edge(p,q,d)` keeps possible labels d from x to
y. For a red d, if x has label d to some high probe then y misses
that probe, since the two neighbours of x have the same sign. Use
the converse as well. For x < y, the code checks whether some P of
colour i is certainly hit by x and missed by y. This is certain if,
in one type of colour i, x hits all probes and y misses some, or y
misses all and x hits some. In either situation, choose a return from
P bounded above by x. Again y has red mark.

* All high probes seen from y with the sign of its mark hit P by rule
  3. Thus every occurrence of that sign has second index i.
* For any type jk with both indices different from i, the mark of
  every K of type jk is 3−dⱼₖ. If y hits K then cyclicity on y,K,W
  forces the sign from y to K to equal that mark. In particular
  dⱼₖ cannot occur in q[j,k].

## Checking witnesses

The table A stores, for each point profile and each diversity label,
the possible profiles of the second point as a bit set. A loop on
profiles is allowed because distinct points may have the same profile.
The function `prune` repeatedly applies these necessary conditions.

* Each retained edge x,y needs a witness z for every legal diversity
  pair of labels x,z and y,z. Here `triangle` implements cyclicity for
  all-red triples, transitivity for all-blue triples, and all mixed
  triples. The converse tables are maintained together, so checking
  the two forward labels suffices.
* Each point needs a neighbour of every diversity label. For each
  d in p[i,j] it also needs a neighbour with label d having one of
  the two profiles for a sample of type ij. This follows by sampling
  a high probe realising d at that point. The mask G stores the
  candidates for each type.

Finally `rooted` assumes an ordinary point of profile r and repeats
the test with the label **from that fixed point** attached to the
profile of each point. Label 0 is reserved for the root itself.
An edge now has to satisfy the triangle with the root, including the
equality cases. A high witness of type ij must have an attached label
in the root's entry r[i,j]. Every surviving decorated profile needs
the indicated edge from the root. If the root is eliminated, profile
r is impossible. Otherwise if a decorated profile (p,d) is eliminated,
no point of profile r can see a point of profile p with label d. This
justifies the deletions made in the original table. Each pruning step
preserves the profiles and edges of any realisation, with an arbitrary
point of the specified profile taken as root when such a point exists.

There are 63 initial profiles. Ordinary pruning leaves 23, and one
pass over roots followed by ordinary pruning leaves none.
