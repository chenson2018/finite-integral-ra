# certgen

Certificate generator for the counts of isomorphism classes of finite integral relation algebras
proved in `Solution/`.

```
cargo build --release
target/release/certgen gen <s> <n> <repo-root> [bmax]     # write Solution/Counts/Atoms<k>/S<s>N<n>/
target/release/certgen plan <s> <n> <bmin> <bmax>         # sampled estimate of certificate size and check time
target/release/certgen ops <s> <n> <bmax> [leaves]        # simulated sharing of big-number operations
target/release/certgen catalog <repo-root> [catalog.json] # write Catalog/ and Solution/Catalog/
target/release/certgen blocks <repo-root> [--write] # reproduce the exterior-block proofs
target/release/certgen ra362 <repo-root> [--write] # reproduce the network proof for 362₁₃₁₆
target/release/certgen ra760 <repo-root> [--write] # reproduce the network proof for 760₁₃₁₆
target/release/certgen ra771 <repo-root> [--write] # reproduce the network proof for 771₁₃₁₆
target/release/certgen ra783 <repo-root> [--write] # reproduce the network proof for 783₁₃₁₆
target/release/certgen ra1248 <repo-root> [--write] # reproduce the network proof for 1248₁₃₁₆
target/release/certgen ra1048 <repo-root> [--write] # reproduce the network proof for 1048₁₃₁₆
target/release/certgen ra1300 <repo-root> [--write] # reproduce the network proofs for 1300₁₃₁₆
target/release/certgen ra79 <repo-root> [--out <directory> | --from <directory>] [--write] # reproduce the Lean proofs for 79₈₃
target/release/certgen certify [--redo | --redo-all] [catalog.json]  # search for the certificates in catalog.json
target/release/certgen enumerate [catalog.json]           # compute the types listed as in Maddux's tables
target/release/certgen literature [catalog.json] [literature.json]  # record what the literature says
target/release/certgen status [catalog.json]              # print the table of progress on representability
target/release/certgen pebbles <pebbles> [catalog.json]   # play the game on the algebras without a certificate
target/release/certgen refine <s> <n> <index> <split> [--seconds T] [--out file] [catalog.json]
                                                          # search for a refinement of a given split
target/release/certgen refine-sweep <list> <dmin> <dmax> <seconds> <log> <certs.json> [catalog.json]
                                                          # the same for a list of algebras and all splits
target/release/certgen refine-splits <s> <n> <index> <atoms> [catalog.json]  # the splits that the sweep tries
target/release/certgen refine-brute <s> <n> <index> <split> [catalog.json]   # decide a small split by enumeration
target/release/certgen refine-lean <certs.json> <position> <out.lean> [catalog.json]
                                                          # scratch Lean file of a certificate of the sweep
```

`<s>` is the number of symmetric diversity atoms, `<n>` the number of pairs of nonsymmetric atoms,
`k = 1 + s + 2n`. `bmax` (default 22, the value used for all committed certificates) bounds the number `b` of
variables handled by one truth table, i.e. tables have `2^b` bits. The generator is deterministic; rerunning it reproduces the
committed files exactly, which `scripts/check-regen.sh` verifies for all types. The headline theorem
in `Solution/Counts/Atoms<k>/Symm<s>Nsymm<n>.lean` imports `Solution.Counts.Atoms<k>.S<s>N<n>.Group` and is proved by
`RACert.S<s>N<n>.count`.

## What is proved, and how

The Lean development (`Solution/Theory`, `Solution/Cert`) reduces
`Nat.card (ofSymmNsymm s n) = N` to kernel computations as follows.

1. **Classification** (`Solution/Theory`). Every finite integral relation algebra with `s`
   symmetric and `2n` nonsymmetric diversity atoms is the complex algebra of a *lawful cycle set*
   `T` on `IntegralAtom (Fin s) (Fin n)`, and two such algebras are isomorphic iff their cycle
   sets are related by an element of the group `Aut s n` of permutations of the atoms fixing the
   identity and commuting with converse. So the count is the number of orbits, and by Burnside's
   lemma `N * |Aut s n| = ∑ σ, #{T lawful | σ T = T}`.

2. **Group certificate** (`Solution/Cert/Group.lean`). The group is listed explicitly, each
   element with its conjugacy class and a conjugator; the checker `checkGroup` validates the
   list, so only one fixed-point count per conjugacy class is needed.

3. **Model counting** (`Solution/Cert/Problem.lean`). For a class representative `σ`, a
   `Problem` describes the lawful cycle sets fixed by `σ` as the models of a Boolean formula:
   the variables are the orbits of diversity triples under the Peircean transformations and
   `σ`, and the formula is the conjunction of the associativity conditions of one quadruple of
   atoms from each orbit under the dihedral symmetries of a quadruple and `σ`. The checker
   `Problem.check` validates the orbit data (`cls`, `reps`, `path`) and the reduction of
   quadruples (`quads`, `wit`); `Problem.fixCountL_eq` is the resulting bijection.

4. **Truth tables** (`Solution/Cert/Eval.lean`). The models are counted `2^b` at a time: the
   first `b` variables are represented by their truth-table columns, which are natural numbers
   with `2^b` bits, and the formula is evaluated with `Nat.land`, `Nat.lor`, `Nat.xor` — the
   operations the Lean kernel performs with GMP — followed by a verified SWAR population count
   (`Solution/Cert/Bits.lean`, `Popcount.lean`). A *leaf* `P.leaf b α` is the number of models
   whose remaining variables are given by the bits of `α`. Small problems are settled by a
   single leaf.

5. **Symmetry** (`Solution/Cert/Sym.lean`, `Orbit.lean`, `SymOrbit.lean`). For large problems
   the leaves are not all evaluated: the symmetries of the problem (the centraliser of `σ`)
   permute the high variables, leaves are constant on orbits, and only one leaf per orbit (its
   minimum, with the orbit size as weight) is needed. The certificate lists the orbit minima in
   files; the minima of a file are checked by one theorem (`checkSeg`: minimality and orbit size
   of every listed assignment), and the total orbit size `2^t` proves that no orbit is missing.
   When a class spans multiple files, its `Defs` module supplies the bit-matrix columns for
   the permutations and checks them once against `cols`. Each segment uses these columns.
   Minima whose high variables already violate a condition are discharged without a truth table
   (`deadR`).

6. **Eliminated variables** (`Solution/Cert/Elim.lean`). Some variables never occur together in
   the condition of a quadruple — in practice the variables `a ≤ a ; a` of the symmetric atoms
   `a`. Given the other variables their conditions are independent, so the number of their
   admissible values is a product and they need not be dimensions of the truth tables:
   `leafE P b m qt ow α` computes `P.leaf (b + m) α` with tables of `2^b` bits. The conditions
   not depending on the `m` eliminated variables (`qt`) give the table of admissible assignments;
   for the `i`-th eliminated variable the conditions depending on it (`ow[i]`) are evaluated for
   both of its values, which gives the tables of positions where it is forced or free; the tables
   of the positions with exactly `j` free variables are maintained (`frL`, `stepE0`), and the
   leaf is `∑ j, 2^j * popcount (E j)`, computed by a merged SWAR population count
   (`Solution/Cert/WPop.lean`). `checkElim` validates the classification of the conditions; a
   condition whose two sides are the same pair of rows holds trivially and is dropped.

7. **Sharing between leaves** (`Solution/Cert/Elim.lean`, `Side.lean`). The one-stage orbit
   certificates use `sumEvE` to check a weighted sum of leaves in each theorem. The evaluator
   lets the kernel cache each distinct table within a declaration:
   * each side of a condition is pre-classified (`Side`: terms guarded by high variables, and
     terms independent of them), so that evaluating it takes a few reduction steps;
   * the conditions form a binary tree (`QTree`), and every subtree is evaluated as a function of
     the high variables it depends on, given as a literal (`violO t (α &&& mask)`), so that its
     value is shared by all leaves agreeing on these variables;
   * tables are handed on as *expressions* (`Option ℕ`, `SVal`) which the kernel only evaluates
     as arguments of a big-number operation, where the result is cached under the expression;
     a table that is merely passed along is never recomputed.

8. **Product rows and symmetry** (`Solution/Cert/Split.lean`, `Row.lean`). In the identity
   class of (6,0), fix the 20 triples on three distinct diversity atoms up to permutation.
   These give 2,136 hypergraph orbits. In (4,1), use the 16 cycles on three distinct
   converse-orbits, retaining their orientations. These give 1,740 outer orbits. Within
   each representative, ten further cycles specify part of two product rows. The checker
   treats all 1,024 assignments to those cycles in parallel. Each side of an associativity
   equation is a disjunction of positive products, so setting unknown cycles to zero and
   one gives lower and upper bounds. A true lower bound opposite a false upper bound
   rules out the row. Two quadruples can also rule out a row together if they exclude the
   two possible values of the same cycle.

   The outer orbit minimum determines the multiplicity. The generator can relabel that same
   representative to put a sparser pair of product rows in the middle. There are six choices
   for (4,1) and fifteen for (6,0). It compares their projected row counts and checks the
   best alternative against the original plan. Lean verifies the relabelling preserves the
   full leaf count. For a domain of at most 32 indices with no contracted blocks, Lean checks
   that the listed indices are distinct and reproduce the domain mask, then sums them directly.

9. **Contraction and row symmetry** (`Solution/Cert/Contract.lean`, `Factors.lean`,
   `Row.lean`). A quadruple can force a cycle to a constant or force two cycles to agree.
   After these substitutions, a contradiction closes the branch. A surviving system can be
   counted in a compact table or as a product of independent components. The generator
   considers the whole outer case and prefixes fixing four of the ten row bits. It compares
   the estimated cost of checking each contraction with the cost of evaluating the surviving
   rows. On sparse domains even a small component product can cost more to verify than the
   row sum it replaces.

   An atom permutation fixing the outer assignment pairs rows of equal count. A pair outside
   the contracted blocks contributes twice the count of one representative. If either end
   lies in a contracted block, both ends have weight one. This lets Lean use the ordinary
   block count and still exploit symmetry elsewhere. Lean checks the weights on every pair
   and checks that every row in a contracted block has weight one. For example, two blocks
   close by contradiction in the (4,1) proof that outer assignment 3,699 has 3,691,076
   completions. [Generated certificate](../Solution/Counts/Atoms7/S4N1/C0/S3.lean#L137)

The kernel checks the closed Boolean and numeric equations, including the pruning masks, component products and
weighted sums. The final theorems use only `propext`, `Quot.sound` and `Classical.choice`.

## The catalog of small algebras

`catalog.json` lists the integral relation algebras with at most five atoms, each by its diversity
cycles and, where one is known, a certificate that it is representable or that it is not. The
file is the only input of the catalog commands; nothing is read from the web.

The algebras are numbered as in Maddux's *Relation Algebras* (2006), which is the numbering
that the literature uses: $33_{37}$, $32_{65}$ or $1311_{1316}$ there are the algebras
`S1N1.ra33`, `S3N0.ra32` and `S2N1.ra1311` here. The lists are not transcribed: `certgen
enumerate` computes them in the order of Maddux's tables. Such a table has one column for each
potential diversity cycle of the type, given in `catalog.json` as the `columns` of the type, with
the atoms named as in the table. Each labelled algebra has a number, whose bit `j` is set when
the algebra has the cycle of column `j`, and the table lists for each isomorphism class the
labelling with the least number, in increasing order. The computed lists agree on every row, for
all nine types, with the tables of Maddux's preprint *Finite integral relation algebras* (2006),
which consists of excerpts of the book and states this rule; the lists of the types ⟨1, 2, 1⟩ and
⟨1, 4, 0⟩ were also compared with the printed book on a sample of rows. The computed isomorphism
classes of these two types also agree with the output of Jipsen's program `findra.p`, which lists
them in a different order.

[Jipsen's list](https://www1.chapman.edu/~jipsen/gap/ramaddux.html) of the algebras with at most
four atoms, and of those of type ⟨1, 0, 2⟩, follows an earlier list of Maddux (1993), whose
order is different for the types ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨1, 3, 0⟩ and ⟨1, 0, 2⟩. For instance its
algebras 35 of the 37 and 8 of the 65 are $33_{37}$ and $32_{65}$.

Each algebra also has two fields on its representability. `lean` records what the Lean catalog
proves: `"representable"`, `"non-representable"` or `"unproved"`. It is determined by the
certificate, and `certgen` rejects a file where the two do not match. `literature` records what
the literature says: `"representable"`, `"non-representable"`, `"open"` when a source says that
the question is unresolved, or `"not-found"` when no statement about the algebra has been found.
A certificate that contradicts `literature` is reported as a warning.

For the types with at most four atoms, `literature` is what Jipsen's list says about the
isomorphic algebra of that list. For the five-atom
types it is written by `certgen literature` from `literature.json`, and each algebra that it
settles has the key of its source as `reference`; the citations are the `references` of both
files. `literature.json` has statements about single algebras, each described by its cycles as
in the source and found in the catalog by isomorphism, statements about lists of algebras taken
from tables, and these rules:

* An algebra in which one of Maddux's equations (J), (L), (M) fails is not representable. The
  equations are stated in `src/literature.rs`, and the failures are computed. They agree, for
  every one of the 4412 five-atom algebras, with the tables of failures in Maddux's preprint
  *Finite integral relation algebras*, which consists of excerpts of his book, and for all nine
  types with the numbers of failures in Table 1 of his *Relation algebras containing Thompson
  groups* (arXiv:2309.13366). They were also compared with the table of the printed book on
  about 220 of its 2750 rows, on twelve of its pages; all of them agree.
* An algebra with a flexible atom is representable (Comer).
* An algebra with a subalgebra that is non-representable is non-representable, since a
  representation restricts to a subalgebra. The subalgebras are computed. This settles 35
  algebras that the other sources leave out, all of them through the subalgebra $60_{65}$.
* Comer's extension: an algebra is `A[B]` when its diversity atoms are those of two algebras `A`
  and `B`, and its diversity cycles are those of `A`, those of `B`, and the cycles `xyy` with `x`
  in `A` and `y` in `B`. Then it is representable if and only if `A` and `B` are (Comer; stated
  in this form on slides of Maddux). The decompositions are computed, and `A` and `B` are
  algebras of the catalog with fewer atoms. This agrees with every status from another source,
  and settles 214 algebras that they leave out, 206 as representable and 8 as non-representable.

The lists are the algebras that satisfy the three equations and have no 5-dimensional relational
basis, which are not representable (5, 75 and 224 algebras, from the tables of the same
preprint, whose totals they match); Maddux's classification of the 82 symmetric algebras with no
3-cycles; the algebras of type ⟨1, 0, 2⟩ that Jipsen's slides of 2025 give as not known to be
representable or not; the algebras that are the algebra of an association scheme in the
classification of Hanaki and Miyamoto, which is then a representation on a finite set (110
algebras, matched by computation, 86 of which no other source settles; the schemes are in
`schemes.json`); and the algebras of type ⟨1, 0, 2⟩ with no mark in Jipsen's list. That list says
that an algebra with no label is representable, and that this is incomplete for five atoms; in
the source of the page, 44 of the 83 algebras carry a hidden mark `Nonrep?` or `Nonrep????`. The
39 algebras with no mark are taken to be representable. This is an inference, which agrees with
the slides, where exactly the other algebras that are not known to be non-representable are
unknown.

The numbers of algebras of each type with each status are in the table of
[Progress on representability](#progress-on-representability). The search for statements about
single algebras was not exhaustive. For comparison, the slide *A database of finite integral
relation algebras up to 5 atoms* of P. Jipsen, *Computing and formalizing residuated lattices and
relation algebras* (LATD 2025, https://jipsen.github.io/slides/JipsenLATD2025.pdf), gives these
numbers of representable, non-representable and unknown algebras: 39, 29 and 15 of the 83; 298,
783 and 235 of the 1316; and 480, 2048 and 485 of the 3013. It lists the 15 unknown algebras of
the 83, and no algebra of the other two types.
Three disagreements between sources are recorded in the notes of `literature.json`. The algebra
$61_{83}$ is on the list of unknown algebras of the slides but has a representation in the group
Z_13 in unpublished notes of Maddux, so it is recorded as representable. Those notes say that
$65_{83}$ and $69_{83}$ have no 6-dimensional relational basis, while the slides list them as
unknown, so they are recorded as open. Kramer and Maddux ask whether $29_{83}$ is representable,
while it has no mark in Jipsen's list and is not among the unknown algebras of the slides; it is
recorded as open.

`literature.json` records the name used by the source as `label` and the position in the catalog
as `index`. For the algebras that a source gives both by their number in the book and by their
cycles, the two agree.

* `certgen catalog <repo-root>` generates the catalog, its proofs, and its representability challenges.
  The library `Catalog` holds only definitions:
  one file per algebra, `Catalog/Atoms<k>/S<s>N<n>/RA<iiii>.lean`, with the atom structure and its
  `LawfulAtomStructure` instance, and for each type and each number of atoms a module that
  collects the algebras and lists their isomorphism classes as `cls` (`Catalog/Atoms<k>/S<s>N<n>.lean`
  and `Catalog/Atoms<k>.lean`). Each certified algebra has a corresponding theorem statement under
  `Challenges/Catalog/` and a Comparator config at the same relative path under
  `comparator_configs/Catalog/` with a `.json` extension.
  The proofs go under `Solution/Catalog/`. For each algebra, a file with the same path as its
  definition computes the mask of its cycles (`mask_ra<i>`) and, when the algebra has a
  certificate, proves `representable_ra<i>` or `not_representable_ra<i>`. `Symm<s>Nsymm<n>.lean`
  and `Total.lean` in `Solution/Catalog/Atoms<k>/` prove that the listings are bijections onto
  the isomorphism classes (`cls_bijective`): the masks show that the listed algebras are pairwise
  non-isomorphic, and the counts show that none is missing. Each mask is also proved to be the
  least labelling of its class, so that the comparison takes linear time. Before writing, the command checks that every algebra is
  associative and that the algebras of one type are pairwise non-isomorphic.
* `certgen certify` searches for a certificate for every algebra that has none, and stores it in
  `catalog.json`; `--redo` discards the stored ones first. For an algebra whose `literature` is
  `"representable"` or `"non-representable"` the search goes only in that direction, and for the
  others in both, representability first. For representability it tries, in order, a finite
  representation from a colouring of a group of order at most 24, a local strategy, a refinement
  with a local strategy, a valuation colouring of sequences of digits in a base up to 21, a
  decomposition as an
  extension `A[B]` of two algebras with fewer atoms that have a certificate of representability,
  a finite representation on an abelian group of order 25 to 48 or on the integers modulo a
  prime below 100 by Comer's construction, an association scheme of `schemes.json`, a tree of
  tables with at most 10 digits, a tree of tables on its nodes with at most 8 digits, a tree
  of tables with levels with at most 5 digits, a tree of circles with at most 12 sectors, a
  dense linear order divided into at most 9 dense classes, two independent dense orders
  divided into at most 5 dense classes, and
  a model that a Lean file gives for the one
  algebra (`Solution/Theory/WeightedTree.lean` for $32_{83}$, `ProductDepthTree.lean` for
  $231_{1316}$, `RA365.lean` for $365_{1316}$, `TriangleFreeSplit.lean` for $443_{1316}$
  and `RA1042/Representation.lean` for $1042_{1316}$),
  a marked ultrametric space for
  an algebra with four symmetric diversity atoms, and last Comer's construction
  with more cosets, on the integers modulo a prime below 200 with at most 24 cosets, in the cases
  that the earlier search of tables leaves out (more than 12 cosets or a prime above 100), found
  with a SAT solver on the cosets (`src/cayley.rs`), then patches (`src/patches.rs`): a
  certificate of `patches.json`, or patches found with a SAT solver, and last of all rules that
  keep a class of four-point networks (`src/quads.rs`), also found with a SAT solver.
  For non-representability it first checks for a named proof (`obstruction`). The proofs for
  $79_{83}$, $1020_{1316}$, $1041_{1316}$, $1048_{1316}$,
  $1300_{1316}$ and the [games with eight or nine points](src/network/positions.rs) are
  selected by their converse and cycle tables.
  The other methods are a subalgebra with fewer atoms that has a certificate of
  non-representability, a refutation as a tree of steps, and a refutation as a list of lemmas,
  with networks of at most five points. In the Lean files a lemma has the number of points of its
  network, the labels of the network as the digits of a number in base 8, and each earlier lemma
  as how far back it is in the list. The points of a network are numbered so that the edge to
  witness comes first, because the Lean checker enumerates the extensions again and this makes
  the enumeration fail early.
  An algebra with a field `"pebbles": 7` or `"pebbles": 8` in `catalog.json` is also searched
  for a refutation with networks of six points, and with 8 of seven points; `--redo` keeps the
  certificate of such an algebra, and `--redo-all` searches for it again. For these `src/game.rs`
  plays the same game with bit sets of the networks of at most six points, and with the networks
  of seven points, which are too many for that, as a sorted list of isomorphism classes, on
  `CERTGEN_GAME_THREADS` threads (by default `CERTGEN_THREADS`), and `src/pebbles.rs` builds the
  refutation from the classes that the game finds dead. `certgen pebbles <pebbles>` only plays
  the game, on every algebra with five atoms that has no certificate, and prints which of them
  it refutes: this is how the algebras with the field were found. With 7 pebbles the game takes
  between a second and two minutes for an algebra, and with 8 pebbles between seconds and many
  minutes. The
  number of lemmas depends very much on the cycle that is chosen for each lemma: with the first
  cycle that works, the refutation of $1311_{1316}$ has 1.17 million lemmas, and with the cycle
  that has the fewest extensions, among the first six that work the one that needs the fewest
  new lemmas, and one lemma for the four images of a network under the automorphisms of the
  atoms (the exchange of `a` and `b`, and of `r` and its converse), it has 10,013. The game takes
  about seven minutes on six threads and less than 1 GiB, and the choice of the cycles three
  minutes. Such a refutation is a certificate `chunks`, which is kept in a file of its own,
  `certgen/catalog.chunks/S<s>N<n>/<index>.json`, named by the field `chunks` of the algebra in
  `catalog.json`, because these certificates are most of the data: the lemmas are cut into chunks of at
  most 128, by the round of the game and the number of points, and
  `Solution/Theory/Chunks.lean` checks every chunk in a theorem of its own, which assumes the
  lemmas of earlier chunks that it uses. The 91 chunks of $1311_{1316}$ are the modules
  `Solution/Catalog/Atoms5/S2N1/RA1311/Part<c>.lean`, 4.2 MB in all, and take about 9 minutes
  of processor time to check; the largest takes 6 seconds and 2.3 GiB. Chunks of the same round
  and number of points do not depend on each other and are checked in parallel. The checker
  is written for the kernel, as its file explains: with the list functions of the library the
  same refutation takes three times as long.
  With `"pebbles": 9` the game is first played with 8 pebbles to its fixed point, and then with a
  second sparse level: the isomorphism classes of the networks of eight points all of whose
  subnetworks of seven points survive it, listed once each by keeping an extension of a class
  of seven points only when the new point can come last in a canonical order. Lemmas on eight
  points have extensions of nine points, whose points need four bits: a chunk with such a lemma
  is checked by `Solution/Theory/Chunks9.lean`, which is `Chunks.lean` with copies in base 16 and
  uses the same notion of a dead network, so that both kinds of chunks use each other's lemmas.
  `certgen game <s> <n> <index> <pebbles> [--out certificate.json]` plays the game on one
  algebra, and `certgen gametest` compares the game with a slow implementation
  (`src/slowgame.rs`) on random sets of cycles. The level of eight points is small only for the
  algebras whose game with 8 pebbles is fast: about 2 to 3 million classes for those that take
  a few minutes, 167 million for $380_{3013}$ of type ⟨1, 4, 0⟩, and more for the rest.
  An algebra with a field `"search"` in `catalog.json` is first searched by the search that the
  field names, one that takes too long to be tried on every algebra (`src/slow.rs`); as with
  `pebbles`, `--redo` keeps its certificate and `--redo-all` searches for it again, with the same
  result. With `"refine <split>"` the search is for a refinement with a local strategy of that
  shape: the split gives, for each symmetric diversity atom and each pair of nonsymmetric atoms,
  how many symmetric atoms and how many pairs of nonsymmetric atoms of the refinement lie below
  it, as `s.n` (a symmetric atom can be refined by a pair `x`, `x~`). The cycles of the
  refinement are found by `src/refine.rs` with a SAT solver: a candidate set of cycles that maps
  onto the cycles of the algebra is proposed, the row of the strategy of every defect is solved
  exactly, and the conditions on the sides of a row that has no solution are added to the
  problem, until a refinement with a strategy is found or the problem is unsatisfiable, which
  proves that the split has none. Words `key=value` after the split set options of the search
  (`maxcores=1` makes the main problem smaller, which is faster on some slow searches). `certgen
  refine-sweep` runs the search on a list of algebras for every split with a given number of
  atoms, up to the automorphisms, each in a process with a time limit: this is how the algebras
  with the field were found. `certgen refine-brute` decides a small split by enumerating every
  cycle set, independently of the SAT encoding, to validate it. A sweep of this kind found, for
  many of the algebras that are still unproved, that no split into at most eight diversity atoms
  has a refinement with a local strategy; this is a result of the SAT solver, which is not checked
  in Lean. With `"cayley <group>"` the search
  is for a colouring of a group of the list of `src/cayley.rs` (abelian, metacyclic and dicyclic
  groups, products, and some others), with `"orbit Z<n> <u>[,<v>]"` for a colouring of the
  integers modulo `n` that is constant on the orbits of multiplication by the units `u` and `v`,
  and with `"orbit GF<q> <index>"` for a colouring of the field of order `q` by unions of cosets
  of the subgroup of that index of its units, all with a SAT solver; the last two generalize
  Comer's construction to composite moduli and prime powers. The searches `classes` and `orders`
  are described below. With `"bounded <name>"` the certificate is read from the data file
  `catalog.bounded/<name>.json` and kept when its propositional proofs replay (`src/bounded.rs`):
  a certificate `bounded`, for an algebra whose representations are all small, of a shape that a
  theory file for the algebra reduces to finitely many finite checks
  (`Solution/Theory/Bounded2963.lean` for $2963_{3013}$). The data holds a census of the small
  graphs that can occur (`Solution/Theory/FarGraphs.lean`; its certificates of completeness, a
  triangle, a vertex of degree four or an isomorphism for every extension by a vertex, are found
  again by `certgen`), scripts that refute the types of points around a point with four
  neighbours (`Solution/Theory/StarTypes.lean`), and for each remaining graph a *board*: names
  that cover a representation, with the atoms allowed between two names, its frame
  (`Solution/Theory/FarFrames.lean`), and a propositional refutation, the input clauses with the
  rule that justifies each and the learned clauses (`Solution/Theory/Bounded.lean`). `certgen`
  finds again, for each learned clause, the earlier clauses that give it by unit propagation, by
  watched literals as a SAT solver would, and the kernel replays these steps; the refutations
  were found with a SAT solver by another agent of this project. For $2997_{3013}$
  (`Solution/Theory/Bounded2997.lean`) the census goes up to ten vertices, checked in parts
  (`Solution/Theory/FarCensus.lean`), and the boards leave a few *hard* charts that are not
  refuted; instead, a point with a hard chart forces a representation to have 28, 30, 32 or 34
  points, with known numbers of points at each atom and bounds on the intersection numbers of
  each pair. The trace part (`Solution/Theory/TraceCertificate.lean`, data in
  `catalog.bounded/S4N0/2997.traces.json`, `src/traces.rs`) proves that no labelling of that many
  points with these numbers exists: each pair of points gets a score from its intersection
  table, a combination of terms that add up to zero over all pairs (degrees, edge balances and
  differences of two counts of the same closed walks of length four), so that the total score is
  at least the number of points times a norm; but every table that a pair can have, checked in
  the kernel for each pair of profiles, has so small a score that the total is smaller. The
  weights were found by linear programming by another agent of this project.
  The algebras with fewer atoms are searched first, the searches run in parallel, and the
  certificates found so far are written to the file every few seconds. Every search has a fixed
  bound on its work, so that the result does not depend on the machine. The formats are
  described in `src/certify.rs`, and the Lean checkers are `Solution/Theory/FastTable.lean`,
  `FastRefinement.lean` (for local strategies and refinements), `Valuation.lean`,
  `Extension.lean`, `TreeTable.lean`, `NodeTable.lean`, `LevelTable.lean`, `CircleTable.lean`,
  `ClassOrder.lean`, `TwoOrders.lean`, `WeightedTree.lean`, `ProductDepthTree.lean`,
  `TriangleFreeSplit.lean`, `MarkedUltrametric.lean`, `Refutation.lean` and `Chunks.lean`. The
  theorems of the first two
  have the conclusions of those of `FiniteRep.lean`, `Strategy.lean` and `Refinement.lean`, whose
  checks are written for readability and which the generated files no longer use (see
  [Design notes for kernel reduction](#design-notes-for-kernel-reduction)). In a tree of tables
  the points are
  the branches of a tree, as sequences of digits with finite support, and a finite table gives
  the atom of two branches from their digits where they part. In a tree of tables on its nodes
  the points are the nodes of a tree with levels in the rational numbers, and the table has one
  more row and column for the end of a node, so that an atom can be the order of the tree. In a
  tree of tables with levels the atom of two nodes also depends on which of them has the larger
  level; the points are then only the nodes whose level has a 2-adic valuation that encodes their
  digits, so that no two points have the same level while the levels on every branch stay dense.
  The three kinds of tables are found with a SAT solver (the crate `varisat`). A tree of circles
  is a tree of tables with infinitely many digits, the points `q * √2` of the circle of the real
  numbers modulo 1 for the rational numbers `q`, where the atom of two digits is given by the
  sector of their clockwise distance. In a dense linear order divided into dense classes the
  points are the numbers `q + i * √2` for the rational numbers `q` and the classes `i`, and a
  matrix gives the atom of a point and a greater point from their classes; the witnesses of a
  cycle lie below, between or above the two points, so the conditions are finite. A matrix for
  some number of classes gives one for more, by a copy of a class, so the SAT solver first tries
  the largest number and stops there when it has no solution, which is the usual case. With two
  independent dense orders the points are the pairs of rational numbers `(a, b)` at
  `(a + b * √2, a - b * √2)`, in the class given by the 2-adic valuation of `b`, and the atom of a
  pair also depends on its comparison in the second order. Up to 5 classes all matrices are
  tried, and up to 10 those that are invariant under the cyclic group of the classes, which are
  much faster to search and represent most of the algebras found this way. The kernel checks
  such a matrix by comparing, for each entry, the set of pairs of atoms of the triangles on it
  with the set of pairs with a cycle on it, both as numbers. More classes of either kind are
  tried only for the algebras with a field `search` (`classes <n>`, or `orders <n>` with an
  optional group such as `14` or `3x6`, for exactly `n` classes).
  Five models are proved in Lean for one algebra each. The generator recognizes the
  algebra by its cycles. The weighted tree of $32_{83}$ is described below. The tree with
  products of depths of $231_{1316}$ has the points of the same tree, the order of the tree as
  the atom `r`, and `a` or `b` for two unrelated nodes according as the product of their depths
  below the place where they part is larger or smaller than a cut, a positive real number that is
  no such product. The [binary tree for $365_{1316}$](../Solution/Theory/RA365.lean) grows
  one leaf at a time. At a split, each leaf sends one bit to all leaves on the opposite side.
  Two set bits give `a`, two unset bits give `b`, and a single set bit gives an arrow from
  its sender. The leaves sending a set bit on each side get a common color in their subtree,
  forcing arrows between them. A new witness can join either subtree or sit above the root.
  The triangle-free split of $443_{1316}$ starts from the valuation
  representation of $17_{37}$, the algebra with `a` and `b` merged, and builds a representation
  on the natural numbers one point at a time: each new point is a witness of a cycle on two
  earlier points that differs from all earlier points at a digit far beyond their first
  differences with it, and only its edges to these two points may be labelled `b`. Every triple
  with `b` in place of `a` is a cycle of $443_{1316}$ except `bbb`, and a triangle of `b` would
  have been the cycle `bbb` on an edge labelled `b`.
  The [construction for $1042_{1316}$](../Solution/Theory/RA1042/Representation.lean) grows
  finite directed graphs with three blocks. Distinct points in the same block have label
  `b`. Arrows between blocks give `r` and its converse, and the remaining pairs have label
  `a`. Every arrow has a common predecessor, and each ordered pair of distinct points in
  a block has a directed path of length two. A layer of 15 points supplies many of the
  witnesses. To obtain a point receiving an arrow from one old point and neutral to
  another, [the generator](src/ra1042.rs) expands a table of groups into an extension
  by 267 points. Each new point treats old points uniformly within five classes.
  [Lean checks](../Solution/Theory/RA1042/Check.lean) that the extension preserves the
  graph conditions for all permitted edges among the old points.
  A marked ultrametric space (`Solution/Theory/MarkedUltrametric.lean`) gives roles to the four
  symmetric atoms: two halves of one hue, of which one is *marked*, and two more hues. The cycles
  are the triangles whose hues are not all different, except, among the triangles with two
  marked edges, those whose third edge is marked or of a given hue, according to two flags. The
  points are those of a finite ultrametric space, in which the hue of a pair is a function of its
  distance, grown one witness at a time: a witness of two atoms of the same hue is placed beyond
  all distances, and one of two hues just below the distance of the pair, so that the new
  distance is painted with the hue of the first edge; only the two edges of the witness to the
  pair may be marked. This proves $380_{3013}$ and $382_{3013}$, which have no finite
  representation by an argument of Gallai's kind (in a finite complete graph without a triangle of
  three colours, the three colours cannot all span connected graphs), and it applies to two more
  algebras that have local strategies.
  A certificate of patches (`Solution/Theory/Patches.lean`) also builds a representation one
  step at a time. Its networks are labelled by *fine atoms*, an atom
  structure that need only be lawful, with a map onto the atoms of the algebra, and they keep
  some demands witnessed at all times: every pair with a given fine atom has a witness of a given
  pair of atoms. A step attaches a *patch* of a few new points to a pair of old points with a
  given fine atom; the fine atom from a new point to an old point depends only on the fine atoms
  from the two ends of the pair to the old point, as in a local strategy, and that every network
  stays a network is a finite check on the patch, which looks at two old points at a time and may
  use the witnesses that the network keeps. To witness a cycle on a pair, a *plan* attaches
  patches one after the other to pairs of a *frame* that starts with the pair and a third point,
  until a point of the frame is a witness; the frame is a finite table, so each plan is checked
  once for all networks. The certificates of $764_{1316}$, $772_{1316}$, $1166_{1316}$ and
  $1176_{1316}$, with up to eight fine atoms and plans of up to three patches, come from
  constructions by hand (trees of three-point lines with a cyclic order on each line, and
  oriented pentagons of a triangle-free graph) and are stored in `patches.json`, as are those
  of another agent for the oriented `d`-triangles of $2702_{3013}$, $2819_{3013}$, $2821_{3013}$
  and $2969_{3013}$ (with seven fine atoms), the triangle-free `b`-graph of $1690_{3013}$ and
  the `b`-triangles of $1692_{3013}$ (with seventeen), and the two joined eight-point lines of
  $1872_{3013}$, found by another agent's search with patches of up to thirteen points. The
  *witness bundles* of $1120_{3013}$, $1124_{3013}$, $1216_{3013}$, $1694_{3013}$,
  $1696_{3013}$, $1698_{3013}$ and $1886_{3013}$ are found again by the search `factor-cycles` of
  their field `search` (`src/factor_cycles.rs`), from circular pieces of up to ten points. A
  bundle for a cycle `(a, b)` is a patch that *skips* the pairs of the old points that would
  witness `(a, b)`: it says nothing about such a point and is used only when there is none. For
  the other algebras `certify` searches for patches on the atoms of the algebra, attached to the
  pair of the cycle, with a SAT problem for each atom of the pair; the demands to keep witnessed
  start empty and grow by those that have no patch, until none is missing or a demand on the
  identity would have to be kept. With at most three points and no skipped pairs this finds
  $1472_{3013}$, $1476_{3013}$ and $1528_{3013}$ (and $764$, $772$ and $1166$ of 1316 again);
  with at most eight points that may skip the pairs of witnesses it finds $1868_{3013}$ (and
  five of the bundles again).
  A certificate of quads (`Solution/Theory/Quads.lean`) also adds one point at a time, but only
  for cycles that have no witness yet, so a rule need not say anything about an old point with
  the atoms of a witness, and its networks keep a class of *admitted quartets*: every four points
  form one of them. The atom from the new point to an old point is a function of the atoms from
  the two ends of the pair to it, as in a local strategy, and whether a rule keeps the admitted
  quartets is a finite check on the new point and three old points together with the two ends;
  the kernel checks it for all labels among the three old points at once, as one comparison of
  numbers with a field for each third old point. The search, by another agent, chooses the
  admitted quartets and the rules with a SAT solver and adds the conditions on up to three old
  points that a solution violates as clauses. It finds $736_{1316}$ (113 of the 118 quartets of
  four distinct points whose triangles are cycles, and 57 rules), and nothing for the other
  algebras that were unproved; most of them fail already with three old points.

These commands are deterministic, and `scripts/check-regen.sh` verifies that they reproduce the
committed `catalog.json` and Lean files (`scripts/check-regen.sh --catalog` runs only this check,
and `--counts` only the check of the count certificates).

## Progress on representability

The table counts the algebras of each type that have a Lean proof and those that do not, and
the list below it names the algebras that do not. *Proved* means that `Solution/Catalog/` has a
theorem `representable_ra<i>` or `not_representable_ra<i>` for the algebra, generated from a
certificate in `catalog.json`. The table and the list are printed by `certgen status`, and
`scripts/check-regen.sh` checks that they are up to date.

[`PROVING-RUN.md`](PROVING-RUN.md) records the session of 30 November and 1 December 2026 in
which most of the algebras with five atoms were settled: the agents and what they proved, the
build times, and the earlier attempts on $79_{83}$.
Its addendum records the session of 11 December 2026, in which three algebras of its list were
settled: $1891_{3013}$, $2963_{3013}$ and $2997_{3013}$.

<!-- status:begin -->
| Type | Algebras | Proved | Unproved |
|---|---:|---:|---:|
| ⟨1, 0, 0⟩ | 1 | 1 | 0 |
| ⟨1, 1, 0⟩ | 2 | 2 | 0 |
| ⟨1, 0, 1⟩ | 3 | 3 | 0 |
| ⟨1, 2, 0⟩ | 7 | 7 | 0 |
| ⟨1, 1, 1⟩ | 37 | 37 | 0 |
| ⟨1, 3, 0⟩ | 65 | 65 | 0 |
| ⟨1, 0, 2⟩ | 83 | 83 | 0 |
| ⟨1, 2, 1⟩ | 1316 | 1301 | 15 |
| ⟨1, 4, 0⟩ | 3013 | 2988 | 25 |
| **All** | **4527** | **4487** | **40** |

The algebras without a proof, by their numbers in their types:

* ⟨1, 2, 1⟩, 15 of 1316: 740, 785, 1060, 1183, 1189, 1191, 1231, 1237, 1250, 1252, 1273, 1275, 1281,
  1287, 1293.
* ⟨1, 4, 0⟩, 25 of 3013: 1518, 1804, 1856, 1878, 1884, 1887, 1893, 1895, 2747, 2752, 2777, 2781,
  2857, 2873, 2879, 2930, 2934, 2938, 2953, 2957, 2959, 2965, 2967, 2990, 3003.
<!-- status:end -->

Every algebra that the recorded literature settles has a proof here. The last one was
$1311_{1316}$, which is not representable by a theorem of Alm (arXiv:2501.07332): his proof
bounds the size of a representation by Ramsey numbers and excludes the remaining sizes, up to 27
points, with a SAT solver. The proof here is different: a refutation by lemmas with networks of
at most seven points, so that no step of it looks at more than eight points. No refutation
with networks of at most six points exists.

The recorded literature does not settle 635 of the algebras with five atoms. All of them
except those in the list above are proved here to be representable or to be not representable.
None of the algebras in the list has a refutation with networks of at most six points, and none
of the certificates of representability is found for it. For comparison, the slide of Jipsen
cited above counts 15, 235 and 485 algebras of the types ⟨1, 0, 2⟩, ⟨1, 2, 1⟩ and ⟨1, 4, 0⟩
as unknown.

The last entry settled in type ⟨1, 0, 2⟩ was $79_{83}$. Its only forbidden diversity triangles
are the transitive triangle of `r` and the cyclic triangle of `s`. The search for a refutation
with networks of at most seven points did not settle it. The
[Lean proof](../Solution/Theory/RA79/Nonrepresentable.lean) constructs a finite graph from
any proposed representation and shows that none of its possible shapes can satisfy the
witness requirements. The [proof guide](../Solution/Theory/RA79/Nonrepresentation.md)
explains the reduction and gives the command for `certgen ra79`. This command uses Varisat to
repeat the searches and compares the generated Lean modules with the checked-in proofs.
Use `--write` to update them. The optional `--out` and `--from` flags save and replay
the proof inputs.
Both `scripts/check-regen.sh` and `scripts/check-regen.sh --catalog` run the comparison
from scratch without updating the proof files.

For $1020_{1316}$ and $1041_{1316}$, the identity together with the atom `b` gives an equivalence relation.
Fix two distinct points of one equivalence class, called a block. Each point outside that
block has a profile given by the colours on the two edges from the fixed points.
In [1041](../Solution/Theory/Blocks/Nonrepresentable.lean), the possible profiles and
edges between them rule out three or more exterior blocks. In
[1020](../Solution/Theory/Blocks/Nonrepresentable1020.lean), we also choose a pair in
a second block. A point in a third block has a profile relative to each pair, and all
four edges must fit both descriptions. This gives the same bound on the number of blocks.

In both cases, with exactly three blocks we can rename the colours so that a
triangle meeting all three blocks is legal precisely when at least two colours agree.
The witness requirements force each of the other blocks to realize all nine profiles,
which leads to a contradiction upon adjoining a third point of the first block.

Run `certgen blocks .` from the repository root to regenerate and compare the SAT proofs
for the blocks. Add `--write` to replace the generated files. The catalogue regeneration
check also runs this comparison. Varisat supplies resolution hints and Lean checks the
resulting proof terms. Neither the number of points nor the number of blocks is assumed
finite.

The search for $362_{1316}$ uses up to nine points in a move. The other
searches in this table use at most eight.

| Algebra | Search | Input | Lean proof | Reproduction command |
|---|---|---|---|---|
| $362_{1316}$ | [Search](src/ra362/SEARCH.md) | [Positions](src/ra362/positions.txt) | [Proof](../Solution/Theory/RA362/Nonrepresentable.lean) | `certgen ra362 .` |
| $760_{1316}$ | [Search](src/ra760/SEARCH.md) | [Positions](src/ra760/positions.txt) | [Proof](../Solution/Theory/RA760/Nonrepresentable.lean) | `certgen ra760 .` |
| $771_{1316}$ | [Search](src/ra771/SEARCH.md) | [Positions](src/ra771/positions.txt) | [Proof](../Solution/Theory/RA771/Nonrepresentable.lean) | `certgen ra771 .` |
| $783_{1316}$ | [Search](src/ra783/SEARCH.md) | [Positions](src/ra783/positions.txt) | [Proof](../Solution/Theory/RA783/Nonrepresentable.lean) | `certgen ra783 .` |
| $1248_{1316}$ | [Search](src/ra1248/SEARCH.md) | [Positions](src/ra1248/positions.txt) | [Proof](../Solution/Theory/RA1248/Nonrepresentable.lean) | `certgen ra1248 .` |

Each input lists finite labelled networks in the order in which they
can be ruled out. For each one, the [Rust generator](src/network/positions.rs)
finds an edge and a required witness. It checks that no point already
present is a witness and that every legal way to add a witness contains
a network ruled out earlier. The last network consists of a single
`a`-edge, which every representation must contain. Lean verifies the
exclusions using the same checker as the next two proofs.

Run each command from the repository root to compare the generated files
or add `--write` to replace them. These checks also run in
`scripts/check-regen.sh --catalog`.

For $1048_{1316}$, a [network game](src/ra1048/SEARCH.md) rules out even a
single edge of colour `a`. First, small networks supply exclusions that hold
in any representation. Next, fix a directed four-cycle with diagonals of colour `b`
and extend it to eight points in several ways. Tracking pairs of profiles and
changing which eight points are fixed gives new exclusions on six and seven
points. These suffice for the small-network game to reach the contradiction.
The [Lean proof](../Solution/Theory/RA1048/Nonrepresentable.lean) applies the
exclusion to an edge required to exist in every representation.

Run `certgen ra1048 .` to compare the generated files or add `--write` to replace
them. The catalogue regeneration check includes this comparison. The generator
removes unused edge restrictions and steps. Each remaining step requests a
witness for an edge and lists earlier exclusions covering the possible replies.
The [Lean elaborator](../Solution/Theory/Network/Game.lean) constructs a proof
using the triangle table and these earlier lemmas. Identity labels allow the
witness to coincide with an existing point.

For $1300_{1316}$, write `x → y` for an edge of colour `r`. Each arrow has a common
`a`-neighbour of its endpoints. If it has two distinct such neighbours, their
connecting edge must be an arrow or an `a`-edge. These alternatives give the
square and diamond, respectively. Two finite network games exclude the square
first and then the diamond. With uniqueness established, the
[geometric argument](../Solution/Theory/RA1300/Geometry.lean) studies maximal
cliques of `a`-edges through a point. The required witnesses force incompatible
orientations of pentagons. The [final proof](../Solution/Theory/RA1300/Nonrepresentable.lean)
applies these arguments to representations on arbitrary sets.

Run `certgen ra1300 .` from the repository root to search again and compare both
games with the committed Lean files. Add `--write` to replace them. This check
also runs in `scripts/check-regen.sh --catalog`. The same Lean checker applies, with an extra lemma
justifying reversal of every arrow in a network for this particular algebra.

### Possibly new results

[km-problem-1]: https://doi.org/10.1016/j.jlamp.2022.100759
[alm-v1]: https://arxiv.org/pdf/2501.07332v1
[alm-published]: https://doi.org/10.1007/s00012-026-00927-w

These are results proved here for which no proof was found in the literature. The search of the
literature was not exhaustive, so each of them may be known.

* $29_{83}$ is representable (`RACatalog.S0N2.representable_ra29`, by a local strategy, which
  gives a representation on a countable set). Kramer and Maddux (*Relation algebras of Sugihara,
  Belnap, Meyer, and Church*, arXiv:1901.01555v4) ask whether it is representable, as the smallest
  instance of their Problem 2. It has no mark in Jipsen's list and is not among the 15 algebras
  that his slides of 2025 give as unknown.
* $2922_{3013}$ is representable on 25 points (`RACatalog.S4N0.representable_ra2922`, by a
  colouring of the group Z5 x Z5; it is also the algebra of the association scheme number 24 of
  order 25 in the classification of Hanaki and Miyamoto). This is the algebra `A_4([i,i,i+1])` of
  Alm, Andrews and Levet (arXiv:1905.11914v7), who show that it has no representation by Comer's
  method over a prime field and ask, as Problem 8.6, whether it is representable by another
  method.
* $1308_{1316}$ is representable (`RACatalog.S2N1.representable_ra1308`, by a refinement with a
  local strategy of the split `0.1,0.1,0.2`, which gives a representation on a countable set).
  This answers Kramer and Maddux's Problem 1(1). Starting from the same split algebra, part (1)
  adds the `rrr` chain to obtain $1308_{1316}$, and part (3) adds the `rrr~` directed triangle
  to obtain $1311_{1316}$. Both forbid `aaa` and `bbb`. [Kramer and Maddux, Problem 1][km-problem-1]

  Alm left part (1) open and proved in Theorem 4.2 that $1311_{1316}$ is non-representable,
  answering part (3). The Lean result for part (3) is `RACatalog.S2N1.not_representable_ra1311`.
  Alm's 2025 preprint reverses the two problem numbers. His published paper gives the original
  numbering. [Preprint, §§3 and 6][alm-v1] · [Published paper, §§3 and 4][alm-published]

  The refinement for $1308_{1316}$ has eight diversity atoms. Each of `a` and `b` is refined by a
  pair of nonsymmetric atoms, and `r` by two pairs. The work that found it describes the
  representation by hand as follows (this description is not checked here): every point has a
  part in Z3, each part is
  linearly ordered with `r` from a point to a greater one, an edge from the part `i` to the part
  `i + 1` is labelled `a`, `b` or `r` in that direction, and no triangle with one point in each
  part has three equal labels. Unlike for $1311_{1316}$, no Ramsey bound applies: every set of
  points in a linear order with `r` from each point to the greater ones is a network, of any
  size. Whether $1308_{1316}$ has a finite representation is not known; the same work reports,
  by counting arguments, SAT and integer certificates partly checked in a scratch Lean file
  outside this repository, that a finite representation would have at least 28 points.
* $45_{83}$, $56_{83}$, $59_{83}$ and $63_{83}$ are representable
  (`RACatalog.S0N2.representable_ra45` and so on, by valuation colourings with the bases 3, 15, 5
  and 13, on a countable set), and $40_{83}$, $65_{83}$ and $69_{83}$ are not representable
  (`RACatalog.S0N2.not_representable_ra40`, `not_representable_ra65` and `not_representable_ra69`,
  by refutations with seven points for the first and six points for the other two). The slides
  of Jipsen of 2025 list these seven among the 15 algebras of the 83 that are not known to be
  representable or not. For $40_{83}$ the search finds no refutation with six points. For $65_{83}$ and $69_{83}$ this confirms unpublished
  notes of Maddux, according to which a program found in 1992 that they have no 6-dimensional
  relational basis.
* $30_{83}$, $31_{83}$, $32_{83}$, $44_{83}$, $54_{83}$ and $60_{83}$ are representable
  (`RACatalog.S0N2.representable_ra30` and so on), all on countable sets of branches or nodes of
  trees. They are also among the 15 algebras of the slides of Jipsen. $44_{83}$ and $54_{83}$
  have trees of tables with 5 and 10 digits. $60_{83}$ has a tree of circles: the digits are the
  points of a dense subset of a circle with four sectors for the atoms `s`, `r` and their
  converses, and the search finds no table with at most 10 digits
  (`Solution/Theory/CircleTable.lean`). In the other three the atom `s` is the order of a
  dense tree: in $30_{83}$ the three children of a node are in a cyclic order, which gives the
  atom of two unrelated nodes; in $31_{83}$ the deeper of two unrelated nodes comes first, so
  that no two nodes may have the same level; and in $32_{83}$ the depths below the place where
  two nodes part are weighted by powers of two, with infinitely many children of every node
  (`Solution/Theory/NodeTable.lean`, `LevelTable.lean` and `WeightedTree.lean`). For $32_{83}$
  the search finds no table with finitely many digits.
* The algebras of the columns *not-found, proved* of the table, of which 321 are representable
  and 257 are not. No statement about them was found. Most have a local strategy (219) or a
  refutation by lemmas with networks of at most five points (124), as a tree of steps (17), or in
  chunks with networks of six or seven points (101), and a few have a valuation colouring, a
  finite table or a refinement of the fixed family that `certify` tries. The following were left
  unproved by a first pass of `certify` and found later, with the searches and kinds of
  certificates added for them and with the games with 8 and 9 pebbles:
  * 40 refinements with a local strategy found by the search `refine`, with 6 to 9 diversity
    atoms, such as `RACatalog.S4N0.representable_ra2054` (split `0.1,0.1,0.1,0.1`) and
    `representable_ra2926` (split `2.0,1.1,2.0,2.0`);
  * finite tables: $193_{1316}$ on the group S3 x Z5 of order 30 (`cayley Z3:2Z10`), $295_{3013}$
    on Z50 (`orbit Z50 49`), $3006_{3013}$, $3000_{3013}$ and $1700_{3013}$ by Comer's
    construction with 13, 15 and 15 cosets over Z53, Z61 and Z181
    (`RACatalog.S4N0.representable_ra1700`), $1658_{3013}$ on 45 points, whose atoms are,
    according to the work that found the table, the distances in the line graph of Tutte's
    8-cage, and $2706_{3013}$ on Z156, coloured by orbits of a subgroup of the units
    (`factor-polar`);
  * dense linear orders divided into 6, 8 and 11 classes for $275_{3013}$, $301_{3013}$ and
    $304_{3013}$ (`RACatalog.S4N0.representable_ra275` and so on), and two independent dense
    orders for $1181_{1316}$, $1236_{1316}$, $2908_{3013}$, $2992_{3013}$ and $2993_{3013}$, with
    9, 4, 5, 14 and 10 classes (`RACatalog.S2N1.representable_ra1181` and so on);
  * the models of $231_{1316}$, $365_{1316}$, $443_{1316}$ and $1042_{1316}$
    (`RACatalog.S2N1.representable_ra231`, `representable_ra365`, `representable_ra443` and
    `representable_ra1042`);
  * patches for $764_{1316}$, $772_{1316}$, $1166_{1316}$, $1176_{1316}$, the witness bundles
    of $1120_{3013}$, $1124_{3013}$, $1216_{3013}$, $1694_{3013}$, $1696_{3013}$, $1698_{3013}$
    and $1886_{3013}$, and $1690_{3013}$, $1692_{3013}$, $1872_{3013}$, $2702_{3013}$,
    $2819_{3013}$, $2821_{3013}$ and $2969_{3013}$ (from `patches.json`), and for $1472_{3013}$,
    $1476_{3013}$,
    $1528_{3013}$ and $1868_{3013}$ (by the search of patches;
    `RACatalog.S4N0.representable_ra1472` and so on);
  * rules that keep a class of four-point networks for $736_{1316}$
    (`RACatalog.S2N1.representable_ra736`);
  * marked ultrametric spaces for $380_{3013}$ and $382_{3013}$
    (`RACatalog.S4N0.representable_ra380` and `representable_ra382`);
  * refutations with networks of seven points of 34 algebras, by the game with 8 pebbles or,
    for twelve of them, by a guided search of another agent whose refutation is stored as it
    was found: 399, 434, 439, 583, 739, 758, 1017, 1018, 1019, 1158, 1160, 1162, 1168, 1173,
    1175, 1230, 1259, 1260, 1267 and 1268 of type ⟨1, 2, 1⟩, and 671, 1801, 1802, 1803, 1875,
    1889, 2627, 2650, 2689, 2739, 2820, 2849, 2936 and 2988 of type ⟨1, 4, 0⟩
    (`RACatalog.S2N1.not_representable_ra1158` and so on);
  * refutations with networks of eight points: of $584_{1316}$, $2630_{3013}$ and $2690_{3013}$
    by the game with 9 pebbles, and of $1891_{3013}$ by a guided search of another agent, stored
    as it was found (`RACatalog.S4N0.not_representable_ra1891`): 78,625 lemmas in 2,669 chunks
    of at most 32, a file of 20.5 MB, checked in 3.5 hours of processor time (46 minutes with
    the chunks in parallel). The full game with 9 pebbles was not played to its end on this
    algebra, so `certify --redo-all` would not find this certificate again;
  * bounded searches for $2963_{3013}$ and $2997_{3013}$, whose representations are all finite
    and small (`RACatalog.S4N0.not_representable_ra2963` and `not_representable_ra2997`, the
    certificates `bounded` described above; 0.5 and 2.1 hours of processor time). The
    reductions and the propositional refutations were found by another agent in the session of
    PROVING-RUN.md and brought here on 11 December 2026.

### The open algebras of type ⟨1, 0, 2⟩, one by one

Fourteen algebras of type ⟨1, 0, 2⟩ that the recorded literature gives as open have a proof here:
$29_{83}$ is open by Problem 2 of Kramer and Maddux, and the other thirteen by the slide of
Jipsen. This section summarizes how each certificate was found, what the proof is, and how the
method relates to the literature. The search of the literature was not exhaustive, so "no source
was found" means only that.

A cycle `xyz` of the catalog means $z \le x ; y$: a triangle with the atom `x` from a point `a`
to a point `c`, the atom `y` from `c` to `b`, and the atom `z` from `a` to `b`. So `rrr` is a
transitive triangle of `r` and `rrr~` a cyclic one. A representation is a complete graph with an
atom on every pair of points, in which every triangle is a cycle and every cycle on every pair
has a third point that witnesses it. For an open algebra `certgen certify` tries the certificates
of representability and then those of non-representability, each with a fixed bound, and a
general theorem of `Solution/Theory/` turns a certificate into a proof by `decide +kernel`.

| Algebra | Result | Certificate |
|---|---|---|
| 29 | representable | local strategy |
| 45, 56, 59, 63 | representable | valuation colouring with the bases 3, 15, 5, 13 |
| 44, 54 | representable | tree of tables with 5 and 10 digits |
| 60 | representable | tree of circles with 4 sectors |
| 30 | representable | tree of tables on its nodes with 3 digits |
| 31 | representable | tree of tables with levels with 2 digits |
| 32 | representable | weighted tree, a model for this one algebra |
| 65, 69 | not representable | 54 and 32 lemmas, networks of at most 5 points |
| 40 | not representable | 608 lemmas, networks of at most 6 points |

* **$29_{83}$, local strategy.** For every cycle to witness on a pair, a backtracking search
  looks for a rule that gives the atom from the new point to any other point `w` from the two
  atoms between `w` and the two points of the pair. `Strategy.lean` builds a countable
  representation from such a rule, one point at a time. This is the step-by-step construction of
  the literature, as a game. The argument of Comer for an algebra with a flexible atom is the
  case where the rule is one constant atom; $29_{83}$ has no flexible atom, and its rule depends
  on the two atoms.
* **$45_{83}$, $56_{83}$, $59_{83}$, $63_{83}$, valuation colourings.** The points are sequences
  of digits modulo `p`, and the atom of two points is given by the first digit in which they
  differ, through the difference of the two digits. For $59_{83}$, `p = 5` and the differences 1,
  2, 3, 4 give `r`, `s~`, `s`, `r~`; for $45_{83}$, `p = 3`, with `r` at the even indices and `s`
  at the odd ones. The search enumerates the colourings of the integers modulo `p` for `p` up to
  21. The cycles of the shapes `(a, b, a)`, `(a, b, b)` and `(a, a~, c)` are witnessed at another
  index, so the colouring of one index only has to witness the others. One index alone is the
  colouring of a cyclic group of Comer. No source was found that uses infinitely many indices
  for these algebras.
* **$44_{83}$, $54_{83}$, trees of tables.** The same construction with an arbitrary table on
  finitely many digits in place of a colouring of a group, found with a SAT solver. For
  $44_{83}$ the five digits are a cyclic triangle of `r` with one digit below it and one above it
  in `s`. The table of $54_{83}$ has 10 digits and no description of this kind.
* **$60_{83}$, tree of circles.** There is no table with at most 10 digits. The digits are the
  points of a dense subset of a circle, cut by the clockwise distance into four sectors for
  `s`, `r`, `r~`, `s~`. A finite cyclic group fails only at the ends of the sectors. The triangles
  of this circle are exactly the cycles of $20_{83}$, so the representation consists of sequences
  of points of a representation of $20_{83}$.
* **$30_{83}$, $31_{83}$, $32_{83}$, the order of a dense tree.** In these three the points are
  the nodes of a tree, the atom `s` is its order, and `r` and `r~` label the pairs of unrelated
  nodes. No source was found for any of the three models.
  * In $30_{83}$ a node has three children in a cyclic order, and `x r y` holds when, where the
    two nodes part, the child towards `y` comes just before the child towards `x`. The table was
    found with a SAT solver (`NodeTable.lean`).
  * In $31_{83}$, `x r y` holds when `x` is deeper than `y`. Two unrelated nodes of the same depth
    cannot be labelled, so the levels are rational numbers whose 2-adic valuation encodes the
    path of the node: the levels on every branch stay dense, and no two nodes have the same
    level. The table was found with a SAT solver once the comparison of the levels was part of
    it (`LevelTable.lean`).
  * $32_{83}$ is $31_{83}$ with cyclic triangles of `r`. It was not found by a search: the
    searches for tables have no solution, because a cyclic triangle through two nodes whose
    depths are far apart needs weights without a bound. So a node has infinitely many children,
    and `x r y` holds when the depth of `x` below the place where the two nodes part, times
    `2 ^ u`, is larger than that of `y` times `2 ^ w`, for the children `u` and `w` towards `x`
    and `y`. The levels are the real numbers `a + (2 * e + 1) * √2` for a rational `a` and a
    number `e` that encodes the path, so that two weighted depths are never equal. The model
    was first checked by a simulation and is proved directly in `WeightedTree.lean`; `certgen`
    only recognizes the algebra.
* **$40_{83}$, $65_{83}$, $69_{83}$, refutations by lemmas.** The search computes, up to a fixed
  point, the networks that occur in no representation: a network is such a network when some
  cycle on one of its pairs has only such networks as extensions by a witness. The algebra is
  not representable when the network on a single point is one of them. The certificate lists
  the networks that this uses, each with its cycle and, for every extension, an earlier lemma
  inside it (`Refutation.lean`). This is the method of relational bases of Maddux. If the
  correspondence is as expected, which is not proved here, $65_{83}$ and $69_{83}$ have no
  6-dimensional relational basis, in agreement with the unpublished notes of Maddux of 1992, and
  $40_{83}$ has none of dimension 7 and survives the search of dimension 6. The refutation of
  $40_{83}$ is one in chunks (`Chunks.lean`), with 120 lemmas.

## Design notes for kernel reduction

* The kernel's cost for an operation on big literals is proportional to the size of the result
  (about 0.4 µs per KB: the result is written to fresh memory,
  copied and hashed, and every intermediate value is retained until the end of the declaration),
  and several µs per reduction step of the surrounding bookkeeping, because every intermediate
  expression enters the kernel's caches. Both matter: truth tables of `2^20` bits fit into the
  processor caches together with their operands and give the best throughput.
* Hot loops are written directly with recursors (`List.rec`, `Nat.rec`, `Bool.rec`) and the raw
  `Nat.land`/`Nat.lor`/… functions; equation-compiler definitions and notation type classes cost
  several times more reduction steps.
* The kernel caches the weak head normal form of every expression it meets within a
  declaration, by syntactic equality. This limits the size of one theorem (memory), and it is
  what makes the sharing of step 7 work — provided the arguments of an expensive function always
  have the same syntactic form (`forceL` turns a computed number into a literal), and provided
  big values are consumed as arguments of an operation rather than returned in tail position,
  where the cache is not consulted.
* Generated files set `Elab.async false` because asynchronous elaboration keeps the kernel's
  memory until the end of the file.
* Files are split so that `lake` checks them in parallel. Checking is dominated by memory
  traffic, so the speed-up from many threads is limited (about 3–4 on a 12-thread laptop CPU).
  In a 12-job sample, a (6,0) segment with 160-leaf theorems and shared columns used about
  4 GiB at peak.
  The shared (6,0) definitions module used about 11 GiB while building.
* The same principles make the catalog's certificates of local strategies, refinements and finite
  tables cheap to check. The checks of `Strategy.lean`, `Refinement.lean` and `FiniteRep.lean`
  are written for readability: they loop over triples of points or over the sides of a strategy
  with type-class operations, read the strategy by shifting one number with `k^5` digits, and
  build the atom structure of a refinement and check its associativity. `FastRefinement.lean`
  takes a refinement as a code (the number of atoms, the converses and the mask of the cycles)
  that need only be lawful, not associative; it checks the strategy in one theorem for each label
  of an edge, so that the kernel drops its cache between them, and for each row and side of the
  strategy it checks the conditions on all other sides and all atoms by one comparison of numbers
  with a 16-bit field for each side, two of which depend only on the side's label and are shared
  between the rows. `FastTable.lean` takes a table as one bit matrix for each diversity atom and
  checks, for each point `x` and atom `a`, by a handful of operations on long numbers, that for
  every atom `b` and point `y` some point `z` has `a` from `x` and `b˘` from `y` exactly when
  `(a, b, c)` is a cycle for the atom `c` from `x` to `y`. A table whose cost `k^2 * N^3` exceeds a
  budget is checked in ranges of rows, each in a theorem of its own. Measured with `lake env
  lean` on single files, on a loaded machine where a file that only imports the theory takes
  about 3.7 s and 1 GB: the refinement of $2054_{3013}$ with 9 atoms took 229 s and 17.7 GB
  before and 9.2 s and 1.2 GB after, a local strategy of $1098_{3013}$ 10.2 s and 1.7 GB before
  and 5.5 s and 1.1 GB after, the 73-point table of $2961_{3013}$ 450 s and 17.6 GB before and
  4.4 s and 1.1 GB after, and the 181-point table of $1700_{3013}$, which did not finish before
  (in 195 s and 23 GB), 4.9 s and 1.2 GB after. Below about 40 points a table is at the cost of
  the imports.
* `Patches.lean` checks each patch in a theorem of its own, the plans in batches of 16, each a
  theorem, and the cover of all cycles by the keys of the plans (one number with a bit for each
  key) in one more. In the check of a patch, the condition on two old points with the pairs
  `(p, q)` and `(u, v)` and every label `h` between them is one comparison of two numbers with a
  field of `m` bits for each `(u, v)` (`Tile.between` and `Tile.allowed`), and so is the
  condition on an old witness; the rows are read from numbers built once (`Data.pack`), and
  labels computed on the way are made literals (`FastRef.force`) so that the kernel's cache
  recognises them. Before this, the condition on two old points was a loop over `(u, v, h)` and
  the plans were one theorem, which cost 508 s and 5.9 GB for $1690_{3013}$ (17 fine atoms, 196
  plans) and over 50 minutes and 13 GB for $1692_{3013}$ (a single patch of seven points took
  367 s and 13.4 GB); now they take 79 s and 1.5 GB, and 252 s and 2.1 GB for 47 theorems, each
  below about 15 s, and the other patch certificates 7 to 47 s and at most 1.3 GB per file.

## Status

Wall-clock times below are from one fresh run per type on a 6-core, 12-thread AMD Ryzen AI 5
PRO 340 with 86 GiB RAM and Lean 4.37.0-rc1. Types ran sequentially, and Lake checked modules within
each type in parallel. Both timing columns include process startup and cover all conjugacy classes.

* **Lean check** times `lake --no-cache build +Solution.Counts.Atoms<k>.Symm<s>Nsymm<n>` on the freshly
  generated sources. The project started with an empty build directory. External dependencies
  were cached, and the shared theory and checker were built once before timing the types.
* **certgen** times one release-mode `certgen gen <s> <n> <repo-root>` with the default
  `bmax = 22`, including writing the files. Compiling the release binary is outside the timing.

| Type `(s, n)` | Atoms | Isomorphism classes | Identity-class certificate | Lean check | `certgen` |
|---|---:|---:|---|---:|---:|
| (0,0) | 1 | 1 | 1 leaf | 2.0 s | 2.4 ms |
| (1,0) | 2 | 2 | 1 leaf | 2.0 s | 1.6 ms |
| (0,1) | 3 | 3 | 1 leaf | 2.0 s | 1.6 ms |
| (2,0) | 3 | 7 | 1 leaf | 2.1 s | 2.3 ms |
| (1,1) | 4 | 37 | 1 leaf | 2.1 s | 2.3 ms |
| (3,0) | 4 | 65 | 1 leaf | 2.2 s | 2.9 ms |
| (0,2) | 5 | 83 | 1 leaf | 2.6 s | 4.1 ms |
| (2,1) | 5 | 1,316 | 1 leaf | 2.4 s | 5.4 ms |
| (4,0) | 5 | 3,013 | 1 leaf | 2.7 s | 16 ms |
| (1,2) | 6 | 47,965 | 6 orbit minima, 6 evaluated leaves, 1 eliminated variable | 4.8 s | 0.1 s |
| (3,1) | 6 | 988,464 | 26 orbit minima, 26 evaluated leaves, 3 eliminated variables | 5.5 s | 0.2 s |
| (5,0) | 6 | 3,849,920 | 34 orbit minima, 29 evaluated leaves, 5 eliminated variables | 10.5 s | 0.1 s |
| (0,3) | 7 | 4,492,953 | 24,432 orbit minima, 5,571 evaluated leaves | 39.2 s | 1.3 s |
| (2,2) | 7 | 2,186,435,732 | 277,824 orbit minima, 65,947 evaluated leaves, 2 eliminated variables | 3 min 30 s | 36.7 s |
| (4,1) | 7 | 50,265,788,140 | 1,740 outer orbits, 106,455 standard leaves, 180 contraction conflicts | 4 min 09 s | 32.6 s |
| (6,0) | 7 | 292,352,449,486 | 2,136 outer orbits, 94,213 standard leaves, 4 contraction conflicts | 5 min 01 s | 39.8 s |
| **All types** | | | | **14 min 00 s** | **1 min 51 s** |

The totals sum the unrounded per-type times and exclude building the shared modules and the
top-level target. In the two product-row certificates, each standard leaf uses a `2^20`-bit
table with the independent symmetric loops eliminated. The checker takes the sparse sum for
1,029 outer representatives of (4,1) and 1,655 of (6,0). It counts 586 and 696 representatives,
respectively, after relabelling the product rows. In 17 representatives of (4,1), the same
proof uses both a contracted block and symmetry on the remaining rows.

The four seven-atom types sum to 344,809,166,311 isomorphism classes (`card_ofAtoms_seven`).

`certgen plan <s> <n> <bmin> <bmax>` estimates the certificate size and the single-thread
kernel time of the one-stage orbit method for different choices of low variables in the identity
class. `certgen ops <s> <n> <bmax> [leaves per theorem]` simulates the sharing of big-number
operations in that method.
