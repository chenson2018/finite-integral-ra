# The proving run of 30 November and 1 December 2026

This file records one long session of work on the catalog: what was asked, how the work was
divided among agents, what they proved, what it cost, and where each of them stopped. Its last
two sections describe the state of knowledge on $79_{83}$ and on the other algebras that remain
without a proof, in enough detail to resume the work. It was written by Claude at the end of
the session; like the rest of this README directory it is AI-generated.

Times are UTC. "The run" is the 23.4 hours from 20:15 on 30 November, when the goal below was
set, to 19:39 on 1 December, when the agents were stopped. The session it belongs to began
earlier, on 29 November, and had already produced the catalog, the survey of the literature
and the proofs described in `README.md` up to the refutation of $1311_{1316}$.

A later session, on 11 December 2026, settled three of the 55 algebras that this file lists as
open ($1891_{3013}$, $2963_{3013}$ and $2997_{3013}$). It is recorded in the
[addendum](#addendum-the-session-of-11-december-2026) at the end; the rest of the file is left as
it was written on 1 December.

## Summary

* At the start of the run 165 algebras, all with five atoms, had no proof of representability
  or of non-representability. At the end 55 have none: $79_{83}$, 26 of type ⟨1, 2, 1⟩ and 28
  of type ⟨1, 4, 0⟩. They are listed in `README.md` under "Progress on representability".
* 110 algebras were settled: 84 are representable and 26 are not.
* $1308_{1316}$, which J. F. Alm lists as open (arXiv:2501.07332), is representable, on a
  countable set: `RACatalog.S2N1.representable_ra1308`.
* $79_{83}$ is still open. Two agents worked on it for the whole run; their results are in the
  section "State of knowledge on $79_{83}$" below.
* Two further algebras, 2963 and 2997 of type ⟨1, 4, 0⟩, have kernel-checked proofs of
  non-representability that are not in the repository, because the proofs replay recorded
  searches of 32 MiB and 298 MiB. They are counted among the 55.
* Every proof in the repository is checked by the Lean kernel and depends only on `propext`,
  `Classical.choice` and `Quot.sound`. No human has reviewed the Lean code or the generator.

## The goal and the division of work

The goal, as given: finish the four groups of algebras still without proofs ($79_{83}$,
$1308_{1316}$, the rest of type ⟨1, 2, 1⟩, the rest of type ⟨1, 4, 0⟩); have Codex agents
(GPT-6.2 Astra, high reasoning effort, no sandbox) research approaches to the two resistant
algebras while the coordinating session coordinates implementation; for the rest, look for
incremental improvements and also research new approaches; spare the quota of the coordinating
model by using Opus 5.5 and Astra agents; save progress incrementally.

The work was organized as follows.

* **Coordinating session** (Claude Fable 5.2): wrote the briefs, read the reports, merged
  patches into the repository, ran the installs and builds, and committed on a branch
  `proving-run` (about 50 commits). It wrote little code itself: the pebble sweep driver, the
  installers, the split of the catalog file and the progress table.
* **Research agents** (Codex, GPT-6.2 Astra): each had a working directory, a brief, the rule
  not to modify the repository, a budget of two threads, and the duty to keep `NOTES.md`
  current and to end each round with a `RESULT<n>.md`. When a round ended the coordinating
  session read the final message and resumed the agent with a follow-up brief. Results that
  were certificates went into a `certificates.json` ledger in the agent's directory.
* **Implementation agents** (Claude Opus 5.5 subagents): each turned one thing into the form of
  the repository, in a copy of the generator, and delivered a patch and theory files: a search,
  a faster checker, or a new kind of certificate with its Lean theory.
* **Background computation**: a sweep that played the pebble game with 8 pebbles on every open
  algebra, cheapest first, on three and later five threads; an installer loop that merged new
  refutations and new ledger entries into the catalog every ten minutes, regenerated the Lean
  files, built them and committed.

All working directories are in a run directory `finite-integral-ra-run/`, next to the checkout
of the repository on the machine where the run took place (21 GB, not in the repository):
`CONTEXT.md` is the shared briefing,
`agents/<name>/` the directories of the agents, `sweep/` the pebble sweep, `tools/` the scripts,
`accounting/` the token counts.

### The agents

| Agent | Model | Task | Rounds | Outcome |
|---|---|---|---:|---|
| `codex79-model` | Astra | a representation of $79_{83}$ | 6, the last interrupted | none; lower bounds on finite patch libraries |
| `codex79-refute` | Astra | structure theory and refutation of $79_{83}$ | 6, the last interrupted | structure theory, a Ramsey route with one gap |
| `codex1308` | Astra | $1308_{1316}$ | 2 | representable, by a refinement with split `0.1,0.1,0.2` |
| `codex-survey` | Astra | families of the open algebras, literature, then the smaller symmetric families | 6, the last interrupted | 46 certificates; 2963 and 2997 refuted outside the repository |
| `codex-directed` | Astra | type ⟨1, 2, 1⟩ | 4, the last interrupted | patch proofs, 12 guided refutations, 736, 1181 |
| `codex-factor` | Astra | the family with a nearly flexible atom | 5, the last interrupted | 15 representations from one construction |
| `opus-refine` | Opus 5.5 | SAT search for refinements with a local strategy | | 44 refinements; every split of at most 8 refined atoms excluded for all open algebras |
| `opus-limits` | Opus 5.5 | larger finite searches | | 8 tables; searches `cayley`, `orbit`, `cage8`, `fibered-quadric` |
| `opus-kernel` | Opus 5.5 | cheaper kernel check of refinements | | `FastRefinement.lean`, about 20 times cheaper |
| `opus-table` | Opus 5.5 | cheaper kernel check of tables | | `FastTable.lean`; a 400-point table in 10 s |
| `opus-classes` | Opus 5.5 | kinds `classes` and `orders` | | `ClassOrder.lean`, `TwoOrders.lean`, finders |
| `opus-models` | Opus 5.5 | models for 231 and 443, kind `ultrametric` | | three theory files |
| `opus-patch` | Opus 5.5 | kinds `patches` and `quads` | | `Patches.lean`, `Quads.lean`, searches |
| `opus-nine` | Opus 5.5 | the pebble game with 9 pebbles | | `Chunks9.lean`; 3 refutations, 5 survivals |
| `opus-bounded` | Opus 5.5 | bringing the refutations of 2963 and 2997 into the repository | | unfinished: a checker `Bounded.lean` and a size analysis |
| (documentation) | Opus 5.5 | `README.md` | | one pass at 01:30 on 1 December |

A slip worth knowing when reading the Codex logs: the first follow-up of `codex79-model`,
`codex79-refute` and `codex-survey` was recorded by Codex as a new session, not as a
continuation of the first, so those three agents went on from their notes on disk and the
follow-up brief. The later follow-ups continued the second session.

## What the run added to the repository

New kinds of certificate, each with a theory file under `Solution/Theory/` and a search or a
store of data in `certgen/`; `README.md` describes them:

| Kind | Theory | Origin | Algebras |
|---|---|---|---:|
| `refinement`, found by a SAT search over the cycles of the refinement | `FastRefinement.lean` (check) | prototype of 30 November, `opus-refine` | 41 |
| `patches`: representations built from finite extension rules that add several points | `Patches.lean` | `codex-directed`, `codex-factor`, `opus-patch` | 22 |
| `table`, by SAT over Cayley, orbit and cyclotomic colourings, and two named constructions | `FastTable.lean` (check) | `opus-limits`, `codex-survey`, `codex-factor` | 8 |
| `orders`: dense classes with two independent dense orders | `TwoOrders.lean` | `codex-survey`, `opus-classes` | 5 |
| `classes`: a dense order divided into dense classes | `ClassOrder.lean` | `codex-survey`, `opus-classes` | 3 |
| `ultrametric`: marked ultrametric trees | `MarkedUltrametric.lean` | `codex-survey`, `opus-models` | 2 |
| `quads`: one-point rules with admitted quartets | `Quads.lean` | `codex-directed`, `opus-patch` | 1 |
| `model` `product-depth-tree` | `ProductDepthTree.lean` | `codex-survey`, `opus-models` | 1 |
| `model` `triangle-free-split` | `TriangleFreeSplit.lean` | `codex-survey`, `opus-models` | 1 |
| `chunks` with 8 pebbles: the full game (11) and guided searches (12) | `Chunks.lean` | sweep, `codex-directed` | 23 |
| `chunks` with 9 pebbles | `Chunks9.lean` | `opus-nine` | 3 |

The two faster checkers changed every existing proof of their kinds: a ten-atom refinement went
from 229 s and 17.7 GB to 9 s and 1.2 GB, and the 73-point table of $2961_{3013}$ from 447 s and
17.6 GB to 4.4 s and 1.1 GB. Tables of 181, 243 and 360 points, which the old check could not
finish, take 5 to 8 s.

Other changes: a field `search` in `catalog.json` that names a slow search, which
`certify --redo` keeps and `--redo-all` runs again; `certgen pebbles`, the game with 7 pebbles
as the default second stage of the search for refutations; `certgen/catalog.json` split so that
the certificates in chunks are files of their own under `certgen/catalog.chunks/` (the file had
reached 53 MB); the progress table reduced to proved and unproved, with the list of what
remains. The generator grew from 9,411 to 15,458 lines of Rust and the new theory files have
6,148 lines of Lean. `Solution/Catalog` is 94 MB in 7,629 files, of which 33 MB are the
refutation of $2988_{3013}$, and `certgen/catalog.chunks` is 42 MB.

### Milestones

| Time | Commit | Content |
|---|---|---|
| 30 Nov 20:30 | `f5d5e39b` | start: sweep with 8 pebbles, four Codex agents, two Opus agents |
| 22:39 | `7fc1de58` | fast check of refinements; the SAT search for refinements; first 28 representations |
| 22:42 | `d426d20d` | kind `classes` |
| 23:01 | `caa3dbc3` | $1308_{1316}$ representable |
| 23:28 | `6142d8eb` | models for 231 and 443 |
| 1 Dec 00:48 | `5694eae9` | Cayley, orbit and cyclotomic colourings by SAT |
| 01:11 | `2e963fe2` | fast check of tables |
| 03:33 | `d9abce1b` | kind `patches` |
| 05:41 | `55d32271` | patches that skip existing witnesses; 14 more of type ⟨1, 4, 0⟩ |
| 06:28 | `1bac3bdb` | guided refutations of type ⟨1, 2, 1⟩ |
| 06:33 | `05100eba` | kind `ultrametric` |
| 12:51 | `6c5bcc0c` | the game with 9 pebbles |
| 13:34 | `cf3e80ec` | patches checked in parts |
| 13:54 | `7f4927a4` | kind `quads` |
| 15:52 | `4bb8da99` | the catalog file split |
| 19:39 | | agents stopped |

The number of algebras without a proof was 165 at the start, 123 after 2.5 hours, 102 after 5,
73 after 13, 62 after 20 and 55 at the end.

## Where the agents stopped

All agents were stopped at 19:39 on 1 December, in the middle of a round. Their notes are
current to within their last experiment, and each directory has its `PROMPT.md`, the last
`FOLLOWUP.md` (the brief of the interrupted round) and `LAST.md` (the final message of the last
completed round). To resume a Codex agent: write a new `FOLLOWUP.md` and run
`tools/codex.sh <name> resume`.

* `codex79-model`, `codex79-refute`: see the section on $79_{83}$ below.
* `codex-survey`: was shrinking the certificates of 2963 and 2997 and applying the same method
  to the other four bounded algebras (1518, 1878, 2957, 3003).
* `codex-directed`: was running its guided refutation search over every open algebra, with
  networks of 9 points allowed for those that survive 8 pebbles, and working on 365 and 1293.
* `codex-factor`: was completing a patch library for 2967 (17 fine labels) and 2959, and a
  guided refutation of 1891.
* `opus-refine`: the sweep had excluded every split of at most 8 refined atoms for all open
  algebras and was partway through 9 and 10 (`runs/coverage.txt`).
* `opus-bounded`: has a general checker `Bounded.lean` for recorded searches and two boards of
  2963 checked end to end; the generator side is not written.
* The sweep with 8 pebbles: 11 refutations, 27 survivals and 8 games that did not finish in six
  hours. Five games were running when it was stopped. The lists are in the section on the
  remaining algebras.

## Reproducibility

`scripts/check-regen.sh` was run on the final state, with these results.

* **First run, the whole script, at 19:41 on 1 December** (692 s of wall time): the 16 sets of
  count certificates are identical; for the catalog, the enumeration, the status table,
  `Catalog/` and `Solution/Catalog/` are identical, but the two comparisons of `catalog.json`
  after `certify --redo` and after `literature` reported differences. There were two causes,
  both fixed in commit `b5a27029`:
  * Since the split of the catalog file that afternoon the catalog was read through a generic
    JSON value, which sorted the `references` alphabetically; `certify` then wrote them in
    another order than `literature` does. `serde_json` is now built with `preserve_order`.
  * The `orders` certificate of $1181_{1316}$ in the catalog was the matrix of an agent, and the
    finder of the generator finds another matrix with the same number of classes. The catalog
    now has the one that the generator finds.
* **Second run, `--catalog`, at 20:02** (583 s of wall time, 102 minutes of processor time): all
  six comparisons report identical.

What this check does and does not establish:

* `certify --redo` searches again for every certificate except those of the algebras with a
  field `pebbles` or `search`, which it keeps. So the check covers all default finders,
  including the new ones (`classes`, `orders`, `patches`, `quads`, `ultrametric`, the models
  and the cyclotomic colourings by SAT), on all 4,527 algebras.
* `certify --redo-all`, which also replays the kept searches, was not run: the pebble games
  alone take hours (2.6 hours for $2988_{3013}$; 1.1 to 4.5 hours each with 9 pebbles). Each
  named `search` was replayed by the agent that introduced it, which reported an identical
  certificate; the coordinating session did not repeat these replays.
* Three groups of certificates are stored rather than found again by the generator:
  * the 12 refutations of `codex-directed` (`"pebbles": 8`, found by its guided search). Under
    `--redo-all` the generator would play the full game for these algebras and write its own
    refutation in their place; for several of them the sweep had not finished that game in
    six hours;
  * the patch data of 11 algebras in `certgen/patches.json` (764, 772, 1166, 1176 of type
    ⟨1, 2, 1⟩; 1690, 1692, 1872, 2702, 2819, 2821, 2969 of type ⟨1, 4, 0⟩), which were made
    by agents' programs that are not part of the generator;
  * nothing else: the other new certificates are found by default finders or by a `search`.
* The agents' own verdicts that are not in the repository (2963, 2997) are outside this check.

## Build times

`lake build Solution.Catalog` from built theory files and no built catalog proofs, on the
machine of the run (6-core, 12-thread AMD Ryzen AI 5 PRO 340, 86 GiB), with nothing else
running, at the final state (commit `b5a27029`):

| | |
|---|---|
| Wall time | 36.9 minutes (2,212 s) |
| Processor time | 6.2 hours user, 0.5 hours system |
| Peak memory in use | 15 GiB above the idle machine |
| Modules | 7,615 for 4,527 algebras |

By type, as the sum of the times that Lake reports for the modules (7.0 hours in all, measured
while 12 jobs ran at once): ⟨1, 4, 0⟩ 271 minutes, ⟨1, 2, 1⟩ 142 minutes, ⟨1, 0, 2⟩ 4 minutes,
all smaller types together under 3 minutes.

By kind of certificate:

| Kind | Algebras | Minutes | Seconds per algebra |
|---|---:|---:|---:|
| `chunks`, 8 pebbles | 35 | 153.2 | 263 |
| `refutation` | 2,111 | 99.0 | 2.8 |
| `subalgebra` | 1,047 | 52.6 | 3.0 |
| `strategy` | 790 | 38.4 | 2.9 |
| `chunks`, 7 pebbles | 68 | 31.9 | 28 |
| `chunks`, 9 pebbles | 3 | 10.6 | 212 |
| `patches` | 22 | 10.2 | 28 |
| `lemmas` | 137 | 9.1 | 4.0 |
| `table` | 150 | 5.5 | 2.2 |
| `refinement` | 45 | 3.7 | 4.9 |
| all other kinds | 62 | 3.6 | |
| no certificate (the 55 open algebras) | 55 | 1.9 | 2.1 |

About 2 to 3 seconds per module is the cost of importing, so the kinds at that level cost
almost nothing beyond it. The refutations with 8 pebbles are 36% of the total, and one algebra
is a quarter of the whole build: $2988_{3013}$ takes 63.9 minutes in 400 modules. The next are
$1230_{1316}$ (18.9 minutes, 167 modules) and $1311_{1316}$ (11.3 minutes, 93 modules). The
slowest single modules are the patch proofs of 1692 (243 s) and 1690 (75 s) of type ⟨1, 4, 0⟩.

The top-level `README.md` gives 26 minutes for `lake --no-cache build Solution`, measured
before the catalog of representability existed; that figure covers the counts and was not
measured again here.

## Tokens

Counted from the local transcripts, once per API response, up to 19:40 on 1 December; the
winding down afterwards (this file, the final checks) is not included.

| | Responses | Fresh input | Cached input | Cache writes | Output | Total |
|---|---:|---:|---:|---:|---:|---:|
| Coordinating session, during the run (Fable 5.2) | 394 | 0.8K | 168.5M | 0.60M | 0.25M | 169.4M |
| 10 implementation agents (Opus 5.5) | 2,446 | 5.0K | 728.9M | 27.2M | 1.85M | 758.0M |
| 6 research agents (GPT-6.2 Astra), 11 sessions | | 17.7M | 2,132.1M | | 11.26M | 2,161.1M |
| **The run** | | | | | | **3,088.5M** |
| Coordinating session before the run, from 29 November | 924 | 2.1K | 477.9M | 4.35M | 1.96M | 484.2M |
| 12 subagents before the run (Fable 5.2, one Haiku call) | 754 | 1.5K | 202.2M | 4.19M | 1.58M | 208.0M |
| **The whole session** | | | | | | **3,780.7M** |

The output of the Astra agents includes 5.62M reasoning tokens. Almost everything is cached
input: the agents ran for many hours on long contexts.

Per agent, in millions of tokens: `codex-survey` 535.7, `codex-directed` 438.3,
`codex79-refute` 419.0, `codex79-model` 383.1, `codex-factor` 336.6, `codex1308` 48.4;
`opus-patch` 254.9, `opus-refine` 180.8, `opus-nine` 81.9, `opus-classes` 66.5, `opus-limits`
62.4, `opus-models` 33.0, `opus-kernel` 25.3, `opus-bounded` 23.4, `opus-table` 22.1, the
documentation pass 7.7.

At published list prices this is about $1,820 for the run: $1,445 for the Astra agents, $319 for
the Opus agents and $53 for the coordinating session; and about $2,210 for the whole session.
The rates used, per million tokens: Fable 5.2 $8 input, $40 output, $0.20 cached input, $16 for
one-hour cache writes; Opus 5.5 $4, $20, $0.20 and $5 for five-minute cache writes (Anthropic's
pricing page, read on 1 December 2026); GPT-6.2 Astra $8, $40 and $0.40 cached input (the rates
recorded for an earlier session, not looked up again). How the sessions are actually billed was
not determined.

## Open problems at the end of the run

The two sections that follow were drafted by an agent from the notes and reports of the research
agents, immediately after they were stopped, and were not checked line by line by the
coordinating session. "Kernel-checked" refers to scratch Lean files in the agents' directories,
not to the repository.

Paths are relative to the run directory `finite-integral-ra-run/` described above, unless they
name a file of the repository.
`R/` = `agents/codex79-refute/`, `M/` = `agents/codex79-model/`.

### 1. State of knowledge on 79₈₃

Conventions used by both agents (and below): red = r (atom 1, converse 2), blue = s (atom 3,
converse 4); "forward blue" = s, "x→y" = x r y unless said otherwise. All-red triangles must be
cyclic, all-blue triangles transitive; every other triangle is allowed and every allowed triangle
must be witnessed on every edge. "Kernel-checked" below means a scratch Lean file in the agent's
directory, compiled with `lake env lean` against the repo (it imports `Catalog.Atoms5.S0N2.RA0079`
and `Solution.Theory.Refutation`; the cycle code is tied to `RACatalog.S0N2.ra79` by
`Structure79.sound` in `R/Structure.lean`, representations are `C.Rep X`), with a kernel log whose
axioms are `propext, Classical.choice, Quot.sound`. None of it is in the repository. "LRAT" means
a SAT refutation whose proof was checked by an independent LRAT checker; "computational" means a
C++/Python enumeration without a proof object (sometimes replayed by a second program).

#### 1a. Status

Open. Neither agent claims a direction. The refutation agent's only explicit judgment
(`R/RESULT.md` §15) is that the evidence "gives little basis for assigning odds to
representability"; its last summary (`R/LAST.md`) says "79_83 remains open … whether even one copy
of the critical eight is forced remains open". The model agent's last report (`M/RESULT6.md`) says
"The outside-hue question remains open … No patch certificate has been obtained." The observable
pattern over six rounds: every explicit candidate structure tested (dozens of charts, arrays and
palettes) loses an ordinary game within two to four requests, and the lower bounds on finite patch
certificates keep rising (now ≥ 11 numerical hues, ≥ 15 if properly group-graded); but every
forcing argument toward a contradiction has so far found an escape for the existential player.
No 9-pebble game was played on 79 (not in `agents/opus-nine/results9.txt`); 8 pebbles survive
(`notes79/summary.md`, scratch C program).

#### 1b. Facts established about every representation

**Local structure**
- Products: r;r = r̆+s+s̆; s;s = s+r+r̆; r;r̆ = r̆;r = 1'+s+s̆; every mixed product is everything.
  An R-pair is exactly a pair with s-paths of length two both ways. — kernel (`R/Structure.lean`).
- For each z, the four sets A(z)=r-out, B(z)=r-in, U(z)=s-up, D(z)=s-down partition the rest; A,B
  are r-independent, r-edges only A→B, no s-edge U→D; these conditions are also sufficient for a
  consistent one-point extension. — hand proof (`R/RESULT.md` §2); finite-base impossibility
  kernel (`R/Structure.lean`).
- A(z), B(z) are s-chains without endpoints; every representation is infinite; density of these
  orders is NOT proved. — hand proof; infinite base kernel-checked (`R/Structure.lean`).
- Directed r-diameter 2, no r-K₄, directed s-diameter 3, every s-edge lies on a directed s-square
  whose diagonals are r. — hand proof (`R/RESULT.md` §2.5).
- No modules (no set of ≥ 2 points seen uniformly from outside), so no tree model whose labels are
  functions of meet data; if s is open in a topology then r is open; the intrinsic topology is
  totally disconnected, noncompact. — hand proofs (`R/RESULT.md` §7; first in `notes79/`).
- The four one-point types A,B,C,D over an ordered cyclic r-triangle are each compulsory somewhere,
  and no single ordered cyclic r-triangle realizes all four. — kernel (`R/SignA.lean`,
  `R/Catalog79.lean`, `./check_sign.sh Catalog79`; 637-lemma conditional certificate
  `R/signs-short.json` replayed by `R/replay_sign.py`).
- No homogeneous representation (Cherlin, Prop. 22.1 and Table 21.1). — the agents' reading of the
  literature (`R/RESULT.md` §9, `notes79/cherlin.md`); no finite representation (A(z) has no
  least element) — kernel.
- Every blue pair has ≥ 12 vertices distinguishing its ends by signed red incidence. —
  computational, certified log (`R/difference-certified.log`, `R/RESULT4.md`).

**Global structure**
- Every finite set is covered by the unsigned r-neighbourhoods of three points; hence the base is
  the union of six s-chains (the r-in/r-out halves; proper 6-colouring of the r-graph by
  compactness). — kernel (`finiteCover`, `sixChains` in `R/Structure.lean`); the refinement that
  each pair of classes has internal r-edges from source to sink colour is a hand proof.
- Three red-path-free blocks are necessary and sufficient for a partition into blocks with no
  directed red 2-path (two impossible); every block of size ≥ 3 sees a cyclic red triangle in three
  different blocks. — kernel (`M/RainbowBlocks.lean`, `M/TwoBlockPath.lean`, `M/ThreeCenters.lean`).
- A partition into blue chains in which each class sends forward-blue edges to at most two other
  classes has exactly three classes (also the incoming-only version). — kernel game exclusions of
  14 + 22 raw incidence graphs, raw graphs from LRAT (`M/RESULT5.md`, `M/grade79-raw-kernel.log`).
- Proper abelian chain gradings: two nonzero forward-red offsets are opposite of order 3; ≥ 4 tags
  need ≥ 3 forward-red offsets. — kernel (`M/ChainGrades.lean`). Three forward-blue displacements in
  a proper group grading force a coset of a cyclic group of order 3 — kernel reductions plus
  LRAT/two programs (`M/RESULT5.md`).
- After deleting any finite set the directed blue graph is strongly connected (distance ≤ 5) and
  the unsigned red graph has diameter ≤ 4. — kernel (`R/BlueRoutes.lean`, `R/RedRoutes.lean`).
- Every increasing blue chain carries a point whose red incidence in a fixed direction alternates
  forever. — hand proof plus finite check (`R/RESULT2.md` §17).
- Two finite critical sets (not coverable by two unsigned red neighbourhoods) can never be
  uniformly blue-ordered (all A s B). — kernel (`M/CriticalSplit.lean`); a 26-point two-copy
  network excluded this way (`R/PATCH_HANDOFF4.md`).
- A fixed 22-position red diagram (39 arcs) maps into every representation and is critical. —
  kernel (`M/Critical22.lean`, `M/RedGadget.lean`); ≤ 55 anchors give every pair a common strict
  blue contact (`M/BlueSupports.lean`, kernel); five shattered anchors impossible
  (`M/FinalShattering.lean`, kernel).

**Unboundedness and Ramsey-type results**
- Two-step s-paths on r-pairs: for every m some r-pair has > m s-midpoints. — hand Ramsey proof
  (`R/RESULT.md` §5), not formalized.
- Arbitrarily large uniformly directed r-rectangles between two s-chains. — hand proof
  (`R/RESULT.md` §6).
- Unboundedly many cyclic r-triangles on one edge (over the edges). — Ramsey reduction by hand,
  finite part replayable unit propagation (`R/books_check.py verify`, `R/RESULT.md` §10); no finite
  set meets every cyclic r-triangle (hand).
- Infinitely many internally disjoint blue paths of length 3 on every red pair. — kernel
  (`R/BlueRoutes.lean`).
- Red escape: for infinite U with a red-2-path-free 2-colouring and finite O, some red-by-red
  request on U has every witness outside U ∪ O; finite U satisfy |U| ≤ 4·3^|O|. — kernel
  (`R/RedEscape.lean`).
- Arbitrarily large red fooling families between two blue chains (signed red matched edges, blue
  cross edges), starting on the red successors of any root. — kernel (`M/ChainFooling79.lean`,
  `M/patch6-fooling.log`).
- Under three proper chain classes: distinct points of a class have incomparable red sections on
  each other class. — kernel (`M/ChainSections79.lean`).

**Compulsory configurations (the Ramsey programme)**
- Compulsory twenty: for blue x,y with equal signed rows on a finite F, the five witnesses of the
  packet x→z→y, z→p→x, y→q→z, x→u→q, p→v→y all avoid F; three anchors give a 20-role, 34-arc
  diagram that is critical (vertex-minimal), outside any finite F. — kernel
  (`R/CofiniteBridge.lean`, `R/CofiniteCore.lean`).
- Every image of the twenty has ≥ 12 distinct points (sharp: exactly 13 twelve-point partitions).
  — kernel lower bound (`R/TwentyMinimum79.lean`, `R/TwentyFold79.lean`); partitions by exhaustion
  plus LRAT (`R/twenty5-12-folds.txt`, `R/twenty5-quotient.log`).
- Four pairwise-blue anchors force a twenty on ≥ 14 sites; infinitely many pairwise-disjoint
  copies with a constant internal table and a constant crossing matrix, anchors in any prescribed
  infinite blue bank, avoiding any finite set. — kernel (`R/CoherentFour79.lean`,
  `R/FourTriple79.lean`, `R/CoherentAlong79.lean`, `R/DisjointWide79.lean`); the 4-anchor bound
  also LRAT (`R/twenty5-coherent-four.log`).
- Width dichotomy: either 15-site twenties exist outside every finite set, or (sharp branch) a
  thinned bank carries one of 16 six-role packet quotients and each of the five directed red
  requests on every ordered anchor pair has exactly one witness in the whole representation. —
  16-way classification LRAT (`R/coherent_unary_proof5.py`, `R/twenty5-coherent-sixteen.log`);
  second-bridge and four-arm implications kernel (`R/SharpBridge79.lean`, `R/SharpArm79.lean`).
- Width 15 allows at most two binary (two-endpoint-dependent) directional roles, never the central
  bridge; maxima 0,2,4,6,8,8,10 for caps 14–20. — LRAT (`R/support_mask_proof5.py`,
  `R/twenty5-support-fifteen-masks.log`). Corollary: distinct bridges on all pairs of one bank force
  16-site twenties cofinally (hand + `R/CofiniteBridge.lean`).
- Strong 64-role blocks: each twenty extends (44 fresh points on 22 blue routes) to a strongly
  forward-blue-connected critical block with ≥ 58 sites; infinitely many disjoint identical blocks
  with one crossing matrix M having a fixed red entry; all anchors can be red successors of any
  given p. — kernel (`R/StrongWide79.lean`, `R/StrongWidePaths79.lean`, `R/StrongWideCopies79.lean`,
  `StrongWide79.atPoint`; red-crossing from `R/StrongCores.lean`, `R/StrongCones.lean`).
- Private-triple obstruction: in a repeated triple with one internal red edge, one fixed red bridge
  sign between returns needs an outside witness for every pair. — kernel (`R/PrivateTriple79.lean`).
- Bounded matching number of eight-images ⇒ the union of all minimum transversals is finite and
  definable. — kernel (`R/FiniteTransversal79.lean`).
- Small forced patterns: a red arc with a ≤ 4-point transversal of its midpoints, two-anchor form
  (`R/AnchorContact.lean`, 199 lemmas, kernel); one-red-shade midpoint policies all lose
  (`R/NoSingleRed.lean`, kernel).

#### 1c. Excluded on the model side

Before the run (SAT, mostly exact, none in Lean; `notes79/summary.md`): single circle ≤ 60
sectors; torus cells ≤ 10×10 and 4×4×4; sectors × (order, Z2, Z3) ≤ 35; Z_n × one or two dense
orders; n-coloured dense order n ≤ 9; products of two representable ≤ 5-atom algebras;
interval/tuple algebras; periodic colourings of ℤ, ℤ×Z3; Cayley tables ≤ 61; leaf/node/level/
graded-level/discrete-depth tree tables; tree of circles; dense chains with pairwise shuffles
(≤ 12 chains); coloured ordered classes (≤ 5 colours); coloured circles 2×30, 3×12, 4×9; orders with
valuation classes or integer strips; plane groups; homogeneous 3-constrained expansions by circular
order, betweenness, binary tree; creation-order strategies ≤ 2 copies. Caveat recorded there: the
amalgamation and strategy searches also fail on the tree-representable 30, 31, 32, 44, 54, 60.

Refinements with a local strategy (kr red copies, ks blue copies):
- (1,k) all k and (k,1) all k: kernel (`M/SingleRed.lean` `noSingleRed`, `R/NoSingleRed.lean`,
  `R/NoWeakSingleRed.lean` for the weaker ordinary certificate; `M/AgeInterval.lean` `singleBlue`).
- Before the run: UNSAT (2,2), (3,2), (4,2) (SAT, `notes79/round2-refinements.md`). (1,2) ages fail
  on ≤ 5 points (`M/Age12.lean`, kernel). (2,3) must omit ≥ 4 of 48 mixed fine orbits
  (`R/RESULT3.md`, computational). Palette retractions descend (`R/PaletteRetract.lean`).
- Via the patch bounds below (strategies are one-point patches, `Solution/Theory/Patches.lean`),
  any split with ks ≤ 2 or 1+2(kr+ks) < 11 is excluded; this consequence is our inference, not
  stated by the agents.

Guarded patch certificates (repo kind `patches`, `Solution/Theory/Patches.lean`), all for
arbitrary patch sizes, kept sets and plan lengths unless said:
- ≥ 9 occurring fine hues (`M/PatchLiveShell.lean` kernel + exhaustive 7-hue tables, two C++
  implementations, `M/patch79-small-live-replay.log`); ≥ 2 occurring forward blues
  (`PatchSingleBlue79.split`, kernel); nine hues with one red pair and three blue pairs: LRAT
  (`M/patch79-nine-independent.log`).
- ≥ 11 numerical hues and ≥ 3 occurring forward-blue hues (`M/PatchDoubleCore` kernel + independent
  splitter audit `M/blue79_audit.py`, 1,436 → 352 → 0); every properly group-graded certificate
  ≥ 15 numerical hues, any group (kernel reductions + LRAT, `M/RESULT5.md`); proper three-chain
  displacement chart at 11 and all three 13-hue single-pair extensions excluded
  (`ChainTriangle79.allOrbits` kernel, 19 trees; row eliminations computational with independent
  replay; red-degree split LRAT `M/patch5-red-independent-proof.log`).
- All ten named palettes at every hard mask (`R/NamedPatchMasks.lean`, kernel); arbitrary
  subdivisions of the 27-hue side-pair table (`R/PatchSidePair.lean`, kernel); two freely
  assignable vertex tags (`PatchTags79.twoTags`); chain tags on three named chains
  (`PatchChainTags79.impossible`); empty kept set reduces to an ordinary one-point strategy
  (`PatchEmpty79.flatten`). All kernel (`M/RESULT4.md`).
- Structural: three permanently free, pairwise nonmergeable occurring hues are compulsory, a fourth
  if any red self-test is realized (`M/PatchThreeFree.lean`, `M/PatchFreeTriple.lean`, kernel);
  two-free branch impossible (`M/PatchNoTwoFree.lean`, kernel); five positive outside hues in the
  idempotent two-free branch (conditional; `M/PatchImageCompanion.lean` kernel + two finite
  audits); protected signatures of all universal stages are linearly ordered and a strongly
  blue-connected block lies in one signature (`M/PatchOrderedCuts.lean`, kernel); signed crossing of
  a protected cut factors through root spokes (`M/PatchSignedCut.lean`); reverse-midpoint
  separators are never outgoing root spokes (`M/PatchOutsideReach.lean`); m mixed red pairs with
  pairwise blue cross edges across a protected cut force m outside hues
  (`M/PatchMixedRectangles.lean`, conditional on such a cut). All kernel.
- Bounded-template strategies (bounded number of templates, reselected each round) are excluded
  (`M/RedTwins.lean`, kernel); bounded-depth history-free profile rules fail on a payable demand
  (`M/GapReply.lean` `GapBoard79.anyDepth`, kernel).

Infinite-type candidates:
- One-slot packet charts (any alphabet) — kernel (`R/OneShorePacket.lean`); no finite set of outside
  witnesses repairs such a chart (`R/FinitePacketEscape.lean`).
- Three proper chains with an abelian translation group transitive on each
  (`ThreeChainTranslations79.impossible`); finite-slope coordinate charts (`M/SplitterEscape.lean`);
  everywhere-spiking tie-free three-chain charts (`M/ThreeChainSpikes.lean`). All kernel.
- Valuation-switched rays, balanced dyadic chart (all 52 six-site labellings lose in two moves, also
  on the whole plane and on product antichains), median chart: computational
  (`M/depth_ray_game79.py`, `M/depth6-cells.log`, `M/depth_wedge79.py`).
- Order-cyclic red automorphism of order 3 needs ≥ 13 converse pairs (`M/CyclicWordGlobal.lean`,
  kernel); serial refinements recording cyclic words ≥ 18 (computational, RUP).
- Dense arrays of blocks (copy of a block at each rational, crossing matrix M), complete catalog,
  all M: oriented eight, eight red skeleton, 15-host packet, 15-host fan board, numerical twenty,
  all nine minimum-fold red graphs, the six-role target packets, perfect red matchings on 6 and 8
  roles — all UNSAT with LRAT (`R/role_arrays.py`, `R/dense8-red.lrat`, `R/twenty5-dense.log`,
  `R/twenty5-target-model.log`, `R/twenty5-matched-catalog.log`). Twenty distinct roles and ten
  matched roles: timeout, no verdict.
- Role components of varying signed incidence: sizes 1–7 impossible (LRAT, `R/rolecomponent5.log`);
  8–12 timed out. Finite tables closed under midpoints and cyclic completion on every red chord
  containing a minimum twelve-host twenty: sizes 12–15 impossible (LRAT, `R/twenty5-closed-all.log`).
- Known partial positives (not models): the 18-point network M with an unbounded hereditary class
  surviving two unrestricted moves (`M/sh-1_6.txt`, `M/replay.cc`); an eleven-point completion of
  the 12-position compulsory graph surviving three moves on all s-chain substitutions
  (`M/signed12-third.tar`); the strong twelve-host eight-free array surviving exactly three requests
  (`R/StrongLoss79.lean` gives the 4th-request loss); a 429-point extension paying all 13,097
  products on 29 roles (`R/RESULT2.md`).

#### 1d. The refutation route

The chain as it stood when the run stopped (`R/RESULT5.md`, `R/LAST.md`, `R/NOTES.md` § Sixth):
1. Compulsory twenty outside any finite set — **proved** (kernel, `R/CofiniteCore.lean`).
2. Two critical sets are never uniformly blue-ordered — **proved** (kernel, `M/CriticalSplit.lean`).
3. Infinitely many disjoint identical strongly blue-connected 64-role blocks (≥ 58 sites) with one
   crossing matrix M and a fixed signed red entry, anchors at the red successors of any point —
   **proved** (kernel, `R/StrongWideCopies79.lean`).
4. Every M compatible with three-copy triangle consistency and the witness duties fails —
   **open**. In round 6 the explicit 64-role, three-copy SAT presentation (`R/block_matrix6.cc`,
   with a rooted low/high/return splitter, identical future-anchor columns and route pins;
   25,641 variables, 4,941,019 clauses) is **SAT**; its first model (354 forward, 374 reverse red
   entries) loses a blue-midpoint request on one block plus the stationary poles. A 17-host
   inflation passes all single requests and loses in two (`R/block6-first.json`,
   `R/block6-high.json`). Selecting pair packets before anchors cuts the crossing signature to 23
   symbols / 529 entries (monotone order) or 43 symbols; the monotone width-13 instance is SAT on
   six indices, so width 14 must not be assumed in that order. Unfinished.

The parallel width route:
- If a finite set meets every 15-site twenty (sharp branch): exact-red skeletons all lose within
  three requests on three indices (LRAT replay, `R/twenty5-skeleton-third-lrat.log`), so extra red
  incidences are needed; all 52 eight-containing marked patterns lose for every blue orientation
  (6,835,496 completions → 0 on three indices; computational, `R/twenty5-sharp-final-counts.log`);
  **5,442 eight-free marked patterns remain** (`R/twenty5-sharp-remaining.json`; necessary tests
  only); every bank needs ≥ 8 recurrent roles to close (`R/twenty5-sharp-partners.log`).
- The 15-site alternative: nothing proved about what it forces.

The two remaining gaps as stated at the end (`R/LAST.md`): forcing "could still succeed" via (i) a
twenty on at least fifteen sites outside every finite set, or (ii) an eight using points outside
the extracted chart. Underlying both: whether the critical eight (8 roles, 14 red arcs) occurs at
all in every representation is open. The conditional forcing of eights (`R/AnchoredEight.lean`,
`R/PetalTransversal79.lean`, `R/FoldFour79.lean`) is vacuous: the 15-host source board loses in two
requests on seven hosts (`R/FanLossFirst.lean`, `R/FanLossSecond.lean`) and fold four loses in three
(`R/FoldFourLoss79.lean`). Older singleton gap (`R/RESULT2.md`, `M/HANDOFF.md`): force a known
losing board — the 12-point plane board (`M/PlaneObstruction.lean`) or the 7-point network
(`R/GuidedSeven.lean`) — from a single point. A finite guided refutation would need networks above
the 8-point limit of the current `Chunks` checker (the 3-move twelve-host tree already uses 12
old points).

#### 1e. The model route

- Finite patch library (repo kind `patches`): the open question is whether the number of outside
  hues can be forced to grow without bound (`M/FOLLOWUP.md`). Known: m mixed red pairs with
  pairwise blue cross edges across one protected cut force m outside hues
  (`M/PatchMixedRectangles.lean`); ordinary representations have arbitrarily large such fooling
  families (`M/ChainFooling79.lean`); but strongly blue-connected blocks and the whole distinguishing
  packet of equal-row twins stay inside one protected level (`M/PatchOrderedCuts.lean`,
  `PatchPhaseBridge79.phase`), so the fooling families have not been placed across levels. The
  ordinary graph invariant lies between 3 and 6, so the red-corner obstruction alone cannot grow
  (`M/RESULT5.md` "Scope"). Last in progress: a localized induction on families of full active
  rows (convex for blue 2-paths, closed under red/non-red distinguishers and red bridges) to iterate
  protected cuts to any depth and force separators red on each side at every level — "Establishing
  this in Lean" (`M/NOTES.md`, last paragraph).
- Infinite-type explicit model: the follow-up asked for a candidate with unboundedly many pair
  types (finite sequences / tree node × real depth, as in `Solution/Theory/WeightedTree.lean`,
  `ProductDepthTree.lean`). The coordinate-chart candidates tried were all excluded (§1c); necessary
  conditions now known: unbounded transverse excursions in a bounded primary interval
  (`SplitterEscape`), but not everywhere (`ThreeChainSpikes`), no transitive abelian translations.
  "Testing whether the coefficient geometry itself, without a dyadic restriction, suffices for this
  six-site obstruction" was running (`M/NOTES.md`).
- Specific open item: fold 7 (sole three-colouring skeleton) undecided after 600 adaptive
  three-round resynthesis steps (`M/RESULT5.md`, `M/HANDOFF.md`).

#### 1f. Next steps named last

Refutation agent (`R/FOLLOWUP.md`, `R/NOTES.md` § Sixth, `R/FROM_MODEL6.md`):
1. Enumerate the repeating 64-role crossing matrix M (two- and three-copy triangle laws, forced red
   entry, separator/extension criteria, two-copy witness duties) with replayable certificates; run
   bounded request sequences on 3–4 copies on each survivor; if all fail, assemble one Lean proof
   (Ramsey step already kernel-checked, finite part `decide +kernel`).
2. Hand any surviving M to the model agent as a ℚ-indexed candidate.
3. State the two escapes (15-site twenty cofinally; eight outside the chart) as precise
   sub-questions. In progress: role compression and reverse-blue interval cuts for the 23/43-symbol
   pair-selected encodings.
4. Use the companion's fact that strong blocks have one joint protected signature: mixed witnesses
   must cross levels (`R/FROM_MODEL6.md`).

Model agent (`M/FOLLOWUP.md`, `M/NOTES.md`, `M/RESULT6.md`):
1. Prove (Lean) the localized iterated-cut induction; if it yields unboundedly many outside hues,
   state "no finite guarded patch library" as a theorem with exact hypotheses.
2. Otherwise find the configuration capping m and build that palette through the generator.
3. Propose and test an infinite-type candidate; finish the coefficient-geometry test of the
   six-site obstruction.

#### 1g. Key files

| Path | What |
|---|---|
| `notes79/summary.md` | state before the run, families searched |
| `notes79/round2-refinements.md` | refinement SAT results before the run |
| `R/RESULT.md` | structure theory: local orders, six chains, unboundedness (hand proofs) |
| `R/RESULT2.md` | guided obstructions, compulsory 22/29-role graphs, singleton gap |
| `R/RESULT3.md` | one-slot packets, single-red refinements, escape costs |
| `R/RESULT4.md` | compulsory twenty, strong cores, red crossing, patch palettes |
| `R/RESULT5.md` | width ≥ 14, dichotomy, 64-role blocks, sharp-branch census (latest report) |
| `R/NOTES.md` | § Sixth investigation: unfinished matrix enumeration |
| `R/LAST.md`, `R/FOLLOWUP.md` | last summary; round-6 task |
| `R/Structure.lean` | catalog link, six s-chains, finite cover |
| `R/SignA.lean`, `R/Catalog79.lean` | four compulsory one-point types |
| `R/CofiniteCore.lean` | compulsory twenty outside every finite set |
| `R/CoherentAlong79.lean`, `R/DisjointWide79.lean` | width ≥ 14, disjoint identical copies |
| `R/SharpBridge79.lean`, `R/SharpArm79.lean` | unique witnesses in the sharp branch |
| `R/StrongWideCopies79.lean` | 64-role blocks, constant M with red entry |
| `R/StrongCores.lean`, `R/StrongCones.lean` | red crossing between strong critical sets |
| `R/RedEscape.lean`, `R/BlueRoutes.lean`, `R/RedRoutes.lean` | escape and routing lemmas |
| `R/NoSingleRed.lean` | single red shade refinements excluded |
| `R/FanLossFirst.lean`, `R/StrongLoss79.lean` | losses of conditional source boards |
| `R/block_matrix6.cc` | round-6 64-role three-copy SAT encoding |
| `R/twenty5-sharp-remaining.json` | the 5,442 surviving eight-free sharp patterns |
| `R/run_lean.sh`, `R/check_sign.sh` | replay scripts |
| `M/RESULT.md`, `M/RESULT2.md` | two-round hereditary class; three blocks; plane board |
| `M/RESULT3.md`, `M/RESULT4.md` | refinements; patch bounds ≥ 9 hues |
| `M/RESULT5.md` | ≥ 11 / ≥ 15 hues, three-chain theorem, scope |
| `M/RESULT6.md` | latest: protected cuts, fooling families, chart exclusions |
| `M/HANDOFF.md` | cumulative handoff incl. round-6 paragraphs |
| `M/NOTES.md` | last paragraph: localized induction in progress |
| `M/CriticalSplit.lean` | no two uniformly blue-ordered critical sets |
| `M/ThreeCenters.lean`, `M/RainbowBlocks.lean` | three red-path-free blocks |
| `M/SingleRed.lean`, `M/AgeInterval.lean` | (1,k), (k,1) refinements excluded |
| `M/PatchFreeTriple.lean`, `M/PatchNoTwoFree.lean` | free-hue lower bounds for patches |
| `M/PatchOrderedCuts.lean`, `M/PatchMixedRectangles.lean` | protected cuts; m pairs → m hues |
| `M/ChainFooling79.lean` | arbitrarily large red fooling families |
| `M/ThreeChainSpikes.lean`, `M/SplitterEscape.lean` | chart exclusions |
| `M/check_patch5.py` | rebuilds the patch kernel proofs |
| `M/PlaneObstruction.lean` | 12-point losing board (unforced) |
| `M/sh-1_6.txt`, `M/replay.cc` | 18-point two-round network and replay |


### 2. The remaining algebras of types ⟨1,2,1⟩ and ⟨1,4,0⟩

Paths are relative to the run directory as in Section 1. The open list is the one between `<!-- status:begin -->`
and `<!-- status:end -->` in `certgen/README.md` of the repository: 26 algebras of type ⟨1,2,1⟩ and 28
of type ⟨1,4,0⟩. It agrees with the algebras marked `"lean": "unproved"` in `certgen/catalog.json`
(26 and 28; the script checks this). The 55th open algebra, 79_83 of type ⟨1,0,2⟩, is covered in its own section.

Two of the 28 open ⟨1,4,0⟩ algebras, **2963 and 2997, are already proved non-representable** by
codex-survey with a kernel check outside the repository. Only integration is missing (see (c)).
The other 52 have no proof either way.

#### (a) Per-algebra table

Columns 3–6 come from a script, not from hand copying:
`accounting/section2_table.py` (run it with `python3 -I`; it only reads files). It reads the following files:

* **Family**: the `family` column of `agents/codex-survey/territory.csv`. "One missing ordered
  factorization" is the family with a nearly flexible atom, which codex-factor worked on.
* **8 pebbles**: `sweep/results.txt` (`certgen certify` with 8 pebbles, one thread, 6 h timeout,
  per `tools/sweep.py`). The sweep line for 365, 1020, 1041, 1042 and 2752 is an artefact
  (`survived 0`). opus-nine re-ran the 8-pebble game on these five and got survival
  (times from the table in `agents/opus-nine/RESULT.md`), and the column shows those times.
  "Interrupted at stop" means the game was running when the sweep was stopped (see (d)). For 1884 the
  entry is codex-factor's own full 8-pebble game, written in Python (`agents/codex-factor/GAME1884.md`):
  the singleton survives after 4,876,488 seven-point parents. That run is a separate implementation,
  not the stock sweep.
* **9 pebbles**: `agents/opus-nine/results9.txt`. These are the only full 9-pebble games played.
  opus-nine notes that the 7- and 8-point levels of its 9-pebble game were not exercised by its
  slow-game cross-test, so a 9-pebble *survival* has been checked only by code review.
* **Refinements excluded**: `agents/opus-refine/runs/coverage.txt` (written 1 Dec 18:14). "Size"
  is the number of **refined diversity atoms**, i.e. atoms of the refinement other than the
  identity. A split gives, for each diversity atom (or nonsymmetric pair), `<symmetric copies>.<pairs of
  copies>`. For example `0.1,0.1,0.2` on ⟨1,2,1⟩ means 2+2+4 = 8 refined atoms; this is the split that proved 1308.
  "≤k" means that **no refinement with a local strategy exists for any split with at most k refined
  diversity atoms**. The SAT encoding is exact by the argument in `agents/opus-refine/RESULT.md`
  ("Negative information"), and the exclusion is computational (SAT), not kernel-checked. The bracket
  gives the state at size k+1 when the run was stopped: splits excluded / total, time-outs (60 s
  limit, to be retried at 300 s), and splits not yet run. Not yet run means splits with more "unusual"
  atoms than the current level: the chain was in stage 9 with at most 2 unusual atoms. No split of
  size 11 was run, and size 10 was run only with at most one unusual atom.
* **Latest judgment** is entered by hand (a dictionary in the same script) from the latest report of
  each agent, cited as follows:
  * D2: `agents/codex-directed/RESULT2.md` "Verdict or assessment" column; D3: `RESULT3.md`.
  * S5/S6: `agents/codex-survey/RESULT5.md` and `RESULT6.md`.
  * F4: `agents/codex-factor/RESULT4.md`, "Individual judgments".

  "Kernel, scratch" means a Lean file in the agent's directory checked with `lake env lean` against
  the repository and reporting only the standard axioms. None of these are in the repository.

| Type | Index | Family (territory.csv) | 8 pebbles (sweep) | 9 pebbles (opus-nine) | Refinements excluded (opus-refine) | Latest judgment (hand-entered) |
|---|---:|---|---|---|---|---|
| ⟨1,2,1⟩ | 362 | noncommutative directed | timeout 21600 s | — | ≤8 (at 9: 43/50 excl., 7 t/o, 0 not run) | open (D2); only 2 cycle orbits forbidden |
| ⟨1,2,1⟩ | 365 | noncommutative directed | survived (108 s, opus-nine rerun) | survived 5145 s | ≤9 (at 10: 35/76 excl., 1 t/o, 40 not run) | infinite model? (D2); no finite rep.; a-stars ≅ ℚ (kernel, scratch); last chart killed by Turn365 (D3) |
| ⟨1,2,1⟩ | 740 | noncommutative directed | not played | — | ≤8 (at 9: 21/50 excl., 29 t/o, 0 not run) | representable? (D2); 708 one orbit away |
| ⟨1,2,1⟩ | 760 | commutative directed | timeout 21600 s | — | ≤8 (at 9: 48/50 excl., 2 t/o, 0 not run) | representable? (D2); 786 one orbit away |
| ⟨1,2,1⟩ | 771 | commutative directed | timeout 21600 s | — | ≤8 (at 9: 46/50 excl., 4 t/o, 0 not run) | open (D2) |
| ⟨1,2,1⟩ | 783 | commutative directed | not played | — | ≤9 (at 10: 34/76 excl., 2 t/o, 40 not run) | infinite model? (D2); periodic difference colourings ≤12 excluded |
| ⟨1,2,1⟩ | 785 | commutative directed | not played | — | ≤8 (at 9: 42/50 excl., 8 t/o, 0 not run) | representable? (D2); periodic ≤12 excluded |
| ⟨1,2,1⟩ | 1020 | equivalence blocks | survived (12 s, opus-nine rerun) | survived 1595 s | ≤9 (at 10: 36/76 excl., 0 t/o, 40 not run) | lean negative (S6); block model? (D2) |
| ⟨1,2,1⟩ | 1041 | equivalence blocks | survived (12 s, opus-nine rerun) | survived 1522 s | ≤9 (at 10: 36/76 excl., 0 t/o, 40 not run) | lean negative (S6) |
| ⟨1,2,1⟩ | 1042 | equivalence blocks | survived (606 s, opus-nine rerun) | — | ≤9 (at 10: 28/76 excl., 8 t/o, 40 not run) | weakly lean positive (S6) |
| ⟨1,2,1⟩ | 1048 | noncommutative directed | timeout 21600 s | — | ≤8 (at 9: 44/50 excl., 6 t/o, 0 not run) | infinite model? (D2) |
| ⟨1,2,1⟩ | 1060 | commutative directed | survived 2540 s | — | ≤9 (at 10: 25/76 excl., 11 t/o, 40 not run) | open (D2) |
| ⟨1,2,1⟩ | 1183 | commutative directed | survived 8850 s | — | ≤9 (at 10: 30/76 excl., 6 t/o, 40 not run) | representable? (D2); b;b on old b-edges outstanding |
| ⟨1,2,1⟩ | 1189 | commutative directed | survived 13795 s | — | ≤9 (at 10: 31/76 excl., 5 t/o, 40 not run) | representable? (D2) |
| ⟨1,2,1⟩ | 1191 | commutative directed | not played | — | ≤8 (at 9: 48/50 excl., 2 t/o, 0 not run) | representable? (D2) |
| ⟨1,2,1⟩ | 1231 | noncommutative directed | survived 19901 s | — | ≤8 (at 9: 48/50 excl., 2 t/o, 0 not run) | infinite model? (D2) |
| ⟨1,2,1⟩ | 1237 | noncommutative directed | not played | — | ≤8 (at 9: 45/50 excl., 5 t/o, 0 not run) | representable? (D2) |
| ⟨1,2,1⟩ | 1248 | noncommutative directed | not played | — | ≤8 (at 9: 46/50 excl., 4 t/o, 0 not run) | open (D2) |
| ⟨1,2,1⟩ | 1250 | noncommutative directed | survived 16840 s | — | ≤8 (at 9: 39/50 excl., 11 t/o, 0 not run) | infinite model? (D2) |
| ⟨1,2,1⟩ | 1252 | noncommutative directed | not played | — | ≤8 (at 9: 41/50 excl., 9 t/o, 0 not run) | open (D2) |
| ⟨1,2,1⟩ | 1273 | noncommutative directed | not played | — | ≤8 (at 9: 49/50 excl., 1 t/o, 0 not run) | infinite model? (D2) |
| ⟨1,2,1⟩ | 1275 | noncommutative directed | not played | — | ≤8 (at 9: 39/50 excl., 11 t/o, 0 not run) | infinite model? (D2); 1276 one orbit away |
| ⟨1,2,1⟩ | 1281 | noncommutative directed | not played | — | ≤9 (at 10: 30/76 excl., 6 t/o, 40 not run) | representable? (D2); 1282 one orbit away |
| ⟨1,2,1⟩ | 1287 | commutative directed | not played | — | ≤9 (at 10: 12/42 excl., 7 t/o, 23 not run) | open (D2) |
| ⟨1,2,1⟩ | 1293 | commutative directed | not played | — | ≤9 (at 10: 27/76 excl., 9 t/o, 40 not run) | infinite model? (D2); all neighbourhoods infinite (kernel, scratch); charts still fail (D3) |
| ⟨1,2,1⟩ | 1300 | commutative directed | not played | — | ≤9 (at 10: 36/76 excl., 0 t/o, 40 not run) | open (D2) |
| ⟨1,4,0⟩ | 1518 | bounded base | not played | — | ≤8 (at 9: 348/464 excl., 0 t/o, 116 not run) | unknown; any rep. finite, ≤54 points (kernel, scratch) (S6) |
| ⟨1,4,0⟩ | 1804 | equivalence blocks | survived 105 s | survived 3838 s | ≤8 (at 9: 85/114 excl., 0 t/o, 29 not run) | undecided (S6) |
| ⟨1,4,0⟩ | 1856 | forbidden rainbow | survived 13600 s | — | ≤8 (at 9: 193/266 excl., 6 t/o, 67 not run) | weakly lean negative (S6) |
| ⟨1,4,0⟩ | 1878 | bounded base | not played | — | ≤8 (at 9: 199/266 excl., 0 t/o, 67 not run) | unknown; any rep. finite, ≤54 points (kernel, scratch) (S6) |
| ⟨1,4,0⟩ | 1884 | one missing ordered factorization | not in sweep; survived in codex-factor own game | — | ≤8 (at 9: 199/266 excl., 0 t/o, 67 not run) | favour non-rep. (F4); ≥8 d-neighbours (kernel) |
| ⟨1,4,0⟩ | 1887 | forbidden rainbow | not played | — | ≤8 (at 9: 178/266 excl., 21 t/o, 67 not run) | weakly lean negative (S6) |
| ⟨1,4,0⟩ | 1891 | one missing ordered factorization | timeout 21600 s | — | ≤8 (at 9: 199/266 excl., 0 t/o, 67 not run) | first refutation candidate (F4) |
| ⟨1,4,0⟩ | 1893 | one missing ordered factorization | interrupted at stop (started 15:24; last log 18:09: round 3) | — | ≤8 (at 9: 198/266 excl., 1 t/o, 67 not run) | uncertain (F4) |
| ⟨1,4,0⟩ | 1895 | one missing ordered factorization | not played | — | ≤8 (at 9: 74/114 excl., 11 t/o, 29 not run) | lean representable (F4) |
| ⟨1,4,0⟩ | 2747 | bichromatic constraints | survived 3725 s | — | ≤8 (at 9: 347/464 excl., 1 t/o, 116 not run) | no current judgment (S5 lists it as remaining) |
| ⟨1,4,0⟩ | 2752 | equivalence blocks | survived (909 s, opus-nine rerun) | survived 32276 s | ≤8 (at 9: 348/464 excl., 0 t/o, 116 not run) | weakly lean positive (S6) |
| ⟨1,4,0⟩ | 2777 | bichromatic constraints | interrupted at stop (started 16:04; last log 19:24: round 5) | — | ≤8 (at 9: 78/114 excl., 7 t/o, 29 not run) | lean negative (S6) |
| ⟨1,4,0⟩ | 2781 | bichromatic constraints | timeout 21600 s | — | ≤8 (at 9: 83/114 excl., 2 t/o, 29 not run) | undecided, weakly positive (S6) |
| ⟨1,4,0⟩ | 2857 | bichromatic constraints | timeout 21600 s | — | ≤8 (at 9: 344/464 excl., 4 t/o, 116 not run) | no current judgment (S5 lists it as remaining) |
| ⟨1,4,0⟩ | 2873 | one missing ordered factorization | interrupted at stop (started 17:38; last log 18:59: round 2) | — | ≤8 (at 9: 198/266 excl., 1 t/o, 67 not run) | uncertain (F4) |
| ⟨1,4,0⟩ | 2879 | one missing ordered factorization | not played | — | ≤8 (at 9: 198/266 excl., 1 t/o, 67 not run) | favour finite rep. (F4) |
| ⟨1,4,0⟩ | 2930 | one missing ordered factorization | not played | — | ≤8 (at 9: 348/464 excl., 0 t/o, 116 not run) | favour representable (F4) |
| ⟨1,4,0⟩ | 2934 | one missing ordered factorization | survived 12135 s | — | ≤8 (at 9: 347/464 excl., 1 t/o, 116 not run) | weak pref. representable (F4) |
| ⟨1,4,0⟩ | 2938 | one missing ordered factorization | interrupted at stop (started 18:25; last log 19:18: round 3) | — | ≤8 (at 9: 345/464 excl., 3 t/o, 116 not run) | favour representable (F4) |
| ⟨1,4,0⟩ | 2953 | one missing ordered factorization | interrupted at stop (started 18:09; last log 19:30: round 4) | — | ≤8 (at 9: 348/464 excl., 0 t/o, 116 not run) | weak pref. representable (F4) |
| ⟨1,4,0⟩ | 2957 | bounded base | not played | — | ≤8 (at 9: 348/464 excl., 0 t/o, 116 not run) | unknown; any rep. finite, ≤44 points (kernel, scratch) (S6) |
| ⟨1,4,0⟩ | 2959 | one missing ordered factorization | not played | — | ≤8 (at 9: 348/464 excl., 0 t/o, 116 not run) | uncertain (F4) |
| ⟨1,4,0⟩ | 2963 | bounded base | not played | — | ≤8 (at 9: 348/464 excl., 0 t/o, 116 not run) | **non-representable, kernel-checked outside repo** (codex-survey); see (c) |
| ⟨1,4,0⟩ | 2965 | one missing ordered factorization | not played | — | ≤8 (at 9: 348/464 excl., 0 t/o, 116 not run) | weak pref. representable (F4) |
| ⟨1,4,0⟩ | 2967 | one missing ordered factorization | survived 18145 s | — | ≤8 (at 9: 348/464 excl., 0 t/o, 116 not run) | favour representable (F4) |
| ⟨1,4,0⟩ | 2990 | one missing ordered factorization | not played | — | ≤8 (at 9: 348/464 excl., 0 t/o, 116 not run) | uncertain (F4) |
| ⟨1,4,0⟩ | 2997 | bounded base | not played | — | ≤8 (at 9: 199/266 excl., 0 t/o, 67 not run) | **non-representable, kernel-checked outside repo** (codex-survey); see (c) |
| ⟨1,4,0⟩ | 3003 | bounded base | not played | — | ≤8 (at 9: 199/266 excl., 0 t/o, 67 not run) | unknown; any rep. finite, ≤44 points, not 4-regular (kernel, scratch) (S6) |

#### (b) Per family

**Directed ⟨1,2,1⟩ (26 algebras; codex-directed).**
* Tried, on all of them:
  * Deterministic patch searches in many rule languages (`agents/codex-directed/RESULT2.md`, "What the bounds measure").
  * Class-order matrices.
  * Guided 8- and 9-point refutation searches. Every one of the 26 ended at a *guided* fixed point, with
    the smallest dead board at 4–7 points (`RESULT3.md` table, `pass3/game-results.csv`).
* Known:
  * For all 93 algebras on the frozen roster except the four it solved, a necessary four-old-point condition is
    UNSAT. This excludes, at every size, single-fresh-point libraries whose labels depend only on the
    two endpoint colours (computational, SAT: `patch-rule-bounds.csv`, `PATCH-RULE-BOUNDS.md`). The
    escapes named by the agent are rules that read more old vertices, add several points, or protect
    existing witnesses.
  * Dense class-order matrices are excluded at every size, in Lean for 27 algebras and computationally for
    27 more (`CLASS-MATRIX-BOUNDS.md`).
  * 365 and 1293 have no finite representation, from scratch kernel proofs:
    * For 365: every a-star and every common a-neighbourhood of an arrow is ≅ ℚ in any countable
      representation (`Density365.lean`/`.log`, `Common365.lean`/`.log`).
    * For 1293: every diversity neighbourhood is infinite (`AllDegrees1293.lean`, `all-degrees-kernel.log`).
  * Many further structural theorems for these two are in `RESULT2.md`/`RESULT3.md`.
* Smallest open sub-questions named by the agent:
  * 365: find an interval chart that respects the four-vertex turn restriction `Turn365.lean`.
    The previous chart, which supplied all 782 exterior obligations, contains such a turn (`RESULT3.md`).
    A replacement search was running at 19:24 (`NOTES.md` tail).
  * 1293: the 26-new-chain enlargement (`pass3/cleanlayer/1-71.json`) still fails on 143 of 5,995
    missing orbits. A whole-chart lookahead search was in progress.
  * For the other 24 the agent gives only the hints in the D2 column. Examples: 1183, "getting a b;b
    witness on every old b-edge"; 1189, "every cross-class arrow must acquire a reverse two-arrow path".
    Several algebras are "one orbit away" from an algebra with a local strategy (740/708, 760/786, 1275/1276, 1281/1282).

**Equivalence blocks (1020, 1041, 1042 of ⟨1,2,1⟩; 1804, 2752 of ⟨1,4,0⟩; codex-survey).**
* Pebble games:
  * All five survive 8 pebbles.
  * 1020, 1041, 1804 and 2752 survive 9 pebbles (opus-nine).
  * 1042 was not played at 9 pebbles: 62,495,141 classes on 8 points, about 7 h per round on one thread
    (`agents/opus-nine/RESULT.md`).
* Kernel, scratch, in `agents/codex-survey/lean/`:
  * `classes` matrices are excluded at every size for all five, and `orders` matrices for 1020, 1041,
    1042 and 1804 (`SymmetricStructures5.log`).
  * Every finite block has ≥8 points.
  * Sperner-type bound 3|X∖A| ≤ C(m,⌊m/2⌋), with factor 2 for 2752 (`ThreeSideCatalog.log`).
  * Pair-witness support theorems: 10 catalog corollaries (`PairWitnessCatalog.log`) and `FiveSupports1041.log`.
  * Directed-square dichotomy for 1041/1042 (`OutSquareCatalog.log`).
  * For 1804, an infinite three-block partial construction that misses one colour per exterior point
    (`CutFrame1804.log`).
* Computational:
  * Direct SAT finds no representation on ≤23 points (1020, 2752) or ≤24 points (1041, 1042)
    (`agents/opus-limits/RESULT.md`).
  * For 2752, two-order matrices up to the block/name sizes listed in `RESULT5.md` are excluded.
    Whether 2752 has an `orders` model is open.
* The smallest sub-question for each algebra is in the table "The nine unbounded targets" of `RESULT6.md`.
  * Example, 1042: can two internal pairs share one coherent extension of the nine separate-block witnesses?
  * Example, 1804: can an added anchor give a fixed exterior point its missing third colour?

**Bounded base (1518, 1878, 2957, 3003; 2963 and 2997 proved; codex-survey).**
* Any representation is finite.
* Kernel, scratch:
  * Base-size bounds 54, 54, 44, 44 (`MomentCap1518.log`, `MomentCap2957.log`, `FlowExtremeCatalog.log`,
    `MomentCaps.log`).
  * Each algebra reduces to one SAT board at its bound (`TightPaddedCatalog.log`).
  * 2957 and 3003 have a vertex of sparse valency 5 (`Quartic2957.log`, `Quartic3003.log`).
  * A colour-preserving automorphism of order 5 fixing 2 points is the identity (`SmallFiberCatalog.log`).
* Native, not yet kernel-replayed (`RESULT6.md`): integer counts exclude "orders 54 and 52 for
  1518 and 1878, and 44 and 42 for 2957 and 3003", then 50 and 48 for 1518, 50 for 1878, and 40 for 2957. For 3003
  everything outside 27–36 is excluded, and also 33 and 27, which leaves 28–32 and 34–36.
* Also native: cyclic-orbit, group-orbit (orders 10–28) and order-5 fixed-point scans are all UNSAT.
  These exclude specified model classes only.
* The SAT board searches at the revised maxima timed out at 90 s (`pass6-rootpad-newcaps.log`).
  Unstructured SAT at 22 points timed out at 120 s (opus-limits).
* Smallest next step (`RESULT6.md`): kernel replay of the native order exclusions, then the
  remaining orders one board at a time. No leaning was stated. The siblings 2963 and 2997 are non-representable.

**Forbidden rainbow (1856, 1887; codex-survey).**
* Pebble games: 1856 survives 8 pebbles (13,600 s); 1887 has not been played.
* Kernel, scratch: the distance-one graph is not a Cartesian product of two nontrivial graphs
  (`RainbowFactors1856.lean`, `RainbowFactors1887.lean`).
* Both "weakly lean negative" (S6). Open questions from `RESULT6.md`:
  * 1856: can a prime diameter-three graph give a b;c witness without identifying the two middle colours?
  * 1887: can such a graph avoid an odd cycle of forced colour alternations?

**Bichromatic constraints (2747, 2777, 2781, 2857; codex-survey).**
* 8 pebbles: 2747 survives (3,725 s); 2781 and 2857 timed out at 6 h; 2777 was interrupted (see (d)).
* Kernel, scratch:
  * For 2777 and 2781 the d-graph is not a full Kneser graph of any rank (`KneserAllCatalog.log`),
    nor the disjointness graph of subtrees of a forest (`BichromaticHoleCatalog.log`).
  * 2777 has a compulsory induced near square.
* Open questions (S6):
  * 2777, which leans negative: can that square be extended on all four sides with a triangle-free far graph?
  * 2781: can a partial family of intersecting sets carry the near-edge colouring after one extension?
* **2747 and 2857 have no current judgment or named sub-question.** RESULT6 dropped them from its target
  list. Their only specific results are failed searches (`RESULT4.md`, about 745 distance-shell recolouring tests)
  and instances of the general matching criterion (`MatchingCatalog.log`).

**One missing ordered factorization ("nearly flexible atom", 14 algebras; codex-factor).**
* Patches route, 2967 and 2959:
  * Kernel, scratch: both b and c must split in any Patches proof.
  * The 29-label 2967 language admits no complete Patches proof, for any scripts, tiles or protections
    (`agents/codex-factor/lean/NoStock29.lean`).
  * Further languages are excluded by `DiagonalProbes.lean` and its instances.
  * Best partial results: 2967 on 29 labels has 222 of 394 ordered plans checked in Lean. A protected
    library with 70 plans and 71 tiles is checked (`lean/ProtectedChords2967.lean`). On the 19-label branch,
    the only projected d response fails exactly at the pair of incidences (11,12) with middle a (`lean/OneMiddle2967.lean`).
    For 2959, 72 of 199 plans pass on 15 labels. On 20 labels the fourth diagonal misses exactly two input pairs, and
    Lean proves that two is optimal (`lean/TwoRoots2959.lean`).
* Cyclic group tables for 2959/2967 up to order 400 (1,580,148,736 unions) found nothing (native, `round4/cyclic-scope.log`).
* Refutation side, 1891:
  * Lean lower bounds on forced a-edges (`lean/GallaiCellBounds.lean`).
  * Five small Chunks9 lemma proofs (see (c)), but no singleton.
  * SAT: a 15-point bridge grid needs at least 11 cell a-edges. The first unresolved bound is 11.
* No module (homogeneous block) exists in any representation of the 58 algebras open at the start of that round
  (kernel, `lean/ModuleTest.lean`).
* The smallest open question for each of the 14 is in the F4 table. Examples:
  * 2967: route the c,c witness of ordinary a through c-fibres without a cross a-edge, so that the 11/12 conflict goes away.
  * 1891: force the c,c challenge of the seven-point theorem on one of its six-point deletions with a second bridge.
  * 1884: can a third overlapping d-diamond eliminate the ten-reply orientation?

#### (c) Proved or computed, but not in the repository

**2963 and 2997: non-representable, kernel-checked outside the repo.**

Ledger: `agents/codex-survey/certificates.json`, two entries of kind `bounded-search`. certgen has no importer for this
kind. The entries are the only ones in any `agents/*/certificates*.json` that concern a still-open algebra.
I scanned every ledger; `opus-patch/bundle-certificates.json` is not valid JSON ("Extra data", line 2924), and its
indices 1528, 1694, 1696, 1698 and 1886 are all proved.

Verification:
* The receipts are codex-survey's own `lake env lean` runs, each ending with `not_representable_ra2963` /
  `ra2997` depending only on propext, Classical.choice and Quot.sound:
  * `lean/Verdict2963.log` and `lean/Verdict2997.log`: archive versions.
  * `lean/LeanVerdict2963.log` and `pass6-kernel-text2963.log`: 519.62 s, 63 modules, common theory cached.
  * `pass6-kernel-text2997.log`: 7,097.06 s, 602 modules.
* No other agent re-ran a whole verdict. opus-bounded re-derived two 2963 boards independently, with its
  own CNF, CaDiCaL and checker (`agents/opus-bounded/lean/Proto2963_5_0.lean`, 12.4 s, 2.2 GB;
  `Proto2963_6_10.lean`, 32 s, 3.2 GB).

Artefacts in `agents/codex-survey/` (sizes from `ls`):

| File | Bytes | What |
|---|---:|---|
| `bounded2963.tar.zst` | 33,724,970 (32.2 MiB) | original full archive, root `Verdict2963` |
| `bounded2997.tar.zst` | 312,287,337 (297.8 MiB) | original full archive, root `Verdict2997` |
| `bounded2963-pass6.tar.zst` / `bounded2997-pass6.tar.zst` | 2,312,678 / 110,077,535 | intermediate replacements |
| `bounded2963-standalone.json` | 709,919 | complete ASCII input (R6-source-1), root `LeanVerdict2963`; sha256 `ef5c34b1…` |
| `bounded2997-standalone.json` | 3,799,992 | complete input, root `Smaller2997`, 140 boards (5 by pinned CaDiCaL 2.1.2 recipes) |
| `bounded2997-trace-standalone.json` | 2,639,005 | trace route, root `TraceVerdict2997`: 77 boards + four integer trace certificates (8,631 B) |
| `bounded2997-shared-trace-standalone.json` | 2,638,759 | variant written 19:10; not described in any report |
| `bounded2963-clauses.json` / `bounded2997-clauses.json` | 587,161 / 19,155,741 | R6C1 clause streams (solver-free) |
| `bounded2963-boards.json` / `bounded2997-boards.json` | 28,665 / 297,656 | board masks in the format opus-bounded asked for |
| `bounded2963-min-clauses.json` / `bounded2997-min-clauses.json` | 418,361 / 1,911,310 | minimisation written 19:37–19:38; **not described, not kernel-checked** |

* Format, unpacker and reproduction commands: `HANDOFF-BOUNDED.md`.
* Trace route status: `RESULT6.md` (19:32) calls its clean replay "in progress". `pass6-trace-batch-kernel.log`
  (19:38) ends with `reexpanded 49 elapsed 2530.4` and the standard axioms for `not_representable_ra2997`.
* It is **unclear** whether that replay was complete: only 49 modules were re-expanded, it ran in a temporary directory,
  and `codex.log` shows an earlier path error in the same batch. This needs a confirming rerun.

Integration agent (`agents/opus-bounded/`; RESULT.md, NOTES.md, HANDOFF-FROM-INTEGRATION.md, all 14:45):

* `repo/Solution/Theory/Bounded.lean` (24,321 bytes) is in repo style, has no `sorry` and compiles in 3–4 s. Its oleans
  are under `build/`. It contains:
  * boards with named complete stars and models in a `CycleCode.Rep`;
  * input rules (cover, distinct, triangle, witness, named) with soundness proofs;
  * a `decide +kernel` hinted-RUP replay (`partOk`, `Good.extend`, `false_of_good`).
* The prototype generator is `scripts/bounded_proto.py` (6,849 B).
* Size analysis (`NOTES.md`):
  * A faithful replay of codex's pass-5 tapes would need 9.77 M hints for 2963, about 55 MB of generated Lean
    and about 1 h of kernel time. For 2997 it would need 104 M hints (284 MB as varints): not feasible.
  * A decisions-only certificate with kernel-side propagation is worse: about 6 s per propagation pass on a 46-name board.
  * Measured cost: about 1–1.5 ms per hint and about 15 ms per input rule.
  * The agreed budget is at most about 1 M hints per algebra (20–25 min kernel time, 4–5 MB of Lean).
* Applying that cost model to codex-survey's later figures (my arithmetic, not measured):
  * The current 2963 input, 16 boards with 500,359 clause references (481,386 unit reasons) and 31,700 input rules, would take about 8–13 min for the hints plus about 8 min for the rules.
  * The 2997 trace route, 77 boards with 2,425,863 implications, would take about 40–60 min. That is above budget.
  * The 140-board 2997 fallback (33.2 M implications) is out of reach.
  * The five dominant 2997 boards (30.0 M implications) are already replaced by the trace arithmetic.
* **Still missing for integration:**
  1. A certgen kind `bounded` (a Rust port of `bounded_proto.py`, a board data file, and an importer for the
     ledger entries).
  2. A port of codex's structural reduction into `Solution/Theory`. For 2963 that is the far-graph census and root
     cover, `CompactWalk2963` and `CompactLeaves2963`/`LeafChart2963`. For 2997 it is `HardCover2997`, `HardShell2997`,
     `TraceCertificate`/`TraceSymmetry`, `SharedSelections` and the like. These are currently in codex style under
     `agents/codex-survey/lean/` (512 MB directory).
  3. Generated board files from either the codex exporter (`pass6_integration.py`) or opus-bounded's re-solve.
  4. The catalog theorems.
  5. A decision for 2997 between the trace route and a further shrink.

**Partial patch libraries, 2967 and 2959** (`agents/codex-factor/round4/`). These are not certificates: the
generator's `check_cover` fails on all of them, and only the 1692 control passes (`round4/stockcheck.log`).

| File | Bytes |
|---|---:|
| `TwelveLibrary2967/library.json` (29 labels, 222/394 plans) | 205,468 |
| `Joint2967/library.json` | 75,042 |
| `ProtectedChords2967/library.json` (70 plans, 71 tiles) | 71,804 |
| `Extended2967/library.json` | 46,600 |
| `Extended2959/library.json` (72/199 plans) | 22,205 |
| `multibirth-23.json` (seven-point tile) | 18,543 |

* Replay with `python3 round4/replay4.py`. Lean files are under `lean/`, e.g. `MixedDiagonalPatches.lean` (25,418 B)
  and `TwoMaterialChords2967.lean`.
* What is missing for 2967 is the plans b,b, c,c and d,d on label 17 in the same library, or a split that removes
  the 11/12 conflict. For 2959 it is the fourth diagonal on the 20-label table.

**Guided-refutation exclusions, 1891 and others.** These are lemma libraries, not refutations; none reaches the singleton.
* Chunks9 proofs in `agents/codex-factor/lean/` (scratch):
  * `CellChase714627148578R1891.lean` (1,824 B) and `CellChase577366265729R1893.lean` (954 B).
  * `PairBridge0Ord1R1891.lean` and `PairBridge1Ord0R1891.lean` (1,441 / 1,636 B).
  * `BridgeParent1533652743602R1891.lean` (2,641 B).
* Death lists usable as warm starts:
  * `nine/1891.deaths` (946,712 B), `nine/2959.deaths` (96,510 B).
  * `round3/1891.base` (2,469,651 B) and the round-4 bridge `*.exclusions`.
  * For 1884: `rapid-raw-deaths-1884-8.txt` (433,153 B; 24,057 obstructions from the full 8-pebble fixed point),
    `rapid-obstructions-1884-8.json`, and `lean/NineHex1884.lean` (Chunks9, 55-lemma closure).
* codex-directed's guided runs on all 26 directed and the symmetric open algebras are under
  `agents/codex-directed/pass3/` (`game-results.csv`, `deep/`, `runs/`).

**Other scratch kernel results on open algebras** (structural, none a verdict): the files cited in (b) under
`agents/codex-survey/lean/`, `agents/codex-directed/*.lean` (directory 6.1 GB including `.olean`s) and
`agents/codex-factor/lean/`. No agent proposed integrating them.

#### (d) 8-pebble games: interrupted and never played

The sweep (`tools/sweep.py`, 8 pebbles, 21,600 s timeout, one thread per game; five games were running at once, queue `sweep/queue2.txt`) was stopped
on 1 Dec at 19:39, when `STOP`, `STOP2` and `AUTO-STOP` were created. No `certgen-sweep` process is running now.

**Interrupted** (a log exists but there is no result line; start time is the `.json` mtime). Nothing was
checkpointed, so each must be restarted from scratch:

| Algebra | Started | Last log line |
|---|---|---|
| 4,0,1893 | 15:24 | round 3 (18:09) |
| 4,0,2777 | 16:04 | round 5 (19:24) |
| 4,0,2873 | 17:38 | round 2 (18:59) |
| 4,0,2953 | 18:09 | round 4 (19:30) |
| 4,0,2938 | 18:25 | round 3 (19:18) |

**Never played**, in queue2 order. That order is the order of their 7-pebble times in `logs/pebbles7.log`, 13–58 s:
* 4,0,2990; 4,0,1887; 2,1,740; 4,0,2930; 2,1,1191; 4,0,2965; 2,1,785; 4,0,2879; 4,0,1518;
* 4,0,1895; 4,0,2959; 4,0,2963; 4,0,2997; 2,1,1248; 2,1,1273; 2,1,1287; 2,1,1293; 2,1,783;
* 2,1,1237; 4,0,3003; 2,1,1300; 2,1,1252; 2,1,1275; 4,0,1878; 4,0,1884; 2,1,1281; 4,0,2957.

That is 27 algebras. 2963 and 2997 can be dropped because they are proved. 1884 has codex-factor's own survival result,
and a stock run would only confirm it.

Restarting the queue is the cheapest untried computation: no new code, one thread per game, and either a `refuted`
result with a ready certificate in `sweep/<s>_<n>_<i>.p8.json` or a `survived` that rules out any 8-pebble
certificate. Expect hours per game. The algebras of this kind played last took 3.4–5.5 h or hit the 6 h timeout, even
with 7-pebble times of about 12 s (for example 2967: 18,145 s; 1856: 13,600 s).

The refinement chain of opus-refine (stage 9 with ≤2 unusual atoms, then 300 s retries of 553 time-outs) is a second
cheap continuation (`agents/opus-refine/RESULT.md`, phase 2).

## Addendum: the session of 11 December 2026

Written by Claude at the end of that session. It ran for about eight hours (00:50 to 08:50 UTC)
on the branch `run-55`, with the same run directory and the same division of work: nine research
agents (GPT-6.2 Astra; five of them on $79_{83}$), Opus 5.5 agents for integration, a sweep with
8 pebbles, and the continuation of the search for refinements. 52 algebras remain without a
proof: $79_{83}$, 26 of type ⟨1, 2, 1⟩ and 25 of type ⟨1, 4, 0⟩.

### Settled

| Algebra | Result | Certificate | Modules | Processor time | Commit |
|---|---|---|---:|---:|---|
| $2963_{3013}$ | not representable | `bounded` | 67 | 0.5 h | `2e44cf2c` |
| $1891_{3013}$ | not representable | `chunks`, 9 pebbles, guided | 2,670 | 3.5 h | `1e00d440` |
| $2997_{3013}$ | not representable | `bounded` with trace certificates | 473 | 2.1 h | `7c3c9231` |

* 2963 and 2997 are the two refutations that Section 2(c) describes as kernel-checked outside the
  repository. They were restated on `C.Rep` in repository style (`Solution/Theory/Bounded*.lean`,
  `FarGraphs`, `FarCensus`, `FarFrames`, `StarTypes`, `StarFlow`, `Trace*`), with a generator
  (`certgen/src/bounded.rs`, `traces.rs`) and data files under `certgen/catalog.bounded/`. The
  data were converted once from the research agent's files by scripts that are not in the
  repository. For 2997 the route with 77 boards and four trace certificates was used; its
  census check was rewritten to read each list once, after the first form needed 19 GB a part.
* 1891 is a guided refutation of `codex-factor` ending at the single point, 78,625 lemmas, already
  in the stored format of `chunks`. The full game with 9 pebbles was not played to its end on
  it, so it is a stored certificate like the twelve of `codex-directed`. Its build took 46
  minutes of wall time with another build running; the longest chain of chunks is 315.
* `scripts/check-regen.sh --catalog` reported everything identical for each of the three, in the
  worktree where it was built.

### Not settled

Paths are relative to the run directory, as in Section 1.

* **$79_{83}$**: still open; reports `agents/c79-synth/RESULT.md` and `RESULT2.md`,
  `c79-game/RESULT.md`, `c79-fresh/RESULT.md`, `codex79-refute/RESULT7.md` (with `FORCED.md` and
  `ESCAPES.md`), `codex79-model/RESULT7.md`, and the shared `agents/BOARD.md`. As the agents
  report them:
  * Two statements of Section 1b are too strong as written: the alternation of red incidence is
    proved for some increasing blue chain, not for every one, and the fooling families have blue
    cross edges only for i < j. The reading of Cherlin's classification was derived again and
    stands. No published verdict was found; Jipsen's slides of June 2025 list 79 as unknown.
  * The classes of consistent networks number 123,898 on six points, 12,301,446 on seven and
    2,296,882,812 on eight; the first round of a full game with 9 pebbles was estimated at 61
    hours on two threads and was not played.
  * A rationally indexed array of 64-role blocks survives any three requests. This is a
    computation (355,187,675 products, replayed by a second program), not a kernel check:
    `codex79-refute/current7/StrongArray79.lean` checks the structure of the array and that it
    omits the critical eight. The four compulsory one-point profiles survive five requests
    (computation). One midpoint on eight sites of that array forces a fourth blue chain.
  * Excluded: labellings of the line by finitely many affine inequalities (a proof by hand, of
    which only the separation lemma is kernel-checked); a family of binary automatic
    presentations; recolourings of products of models of $80_{83}$ and $82_{83}$; for abelian
    Cayley models the branch with unique witnesses (kernel-checked lemma), and then, in a late
    report (`c79-synth/ABELIAN.md`), every representation on which an abelian group acts
    regularly: a proof by hand with kernel-checked pieces, which uses published theorems of
    Griesmer, Kneser, and Björklund and Fish that are not checked here.
  * Named as the next question on the side of a refutation: whether three cyclic pages on the
    sides of a red triangle can be forced into one reverse blue interval. On the side of a
    model the agents were last asked for a tower of defences, one for each length of the game
    (enough for a finite algebra), instead of one closed class; that round was interrupted.
* **Bounded base** (1518, 1878, 2957, 3003; `agents/codex-survey/RESULT7.md`): by scratch
  kernel proofs every representation of 1878 has 25 to 50 points, of 2957 23 to 42, of 3003 25
  to 40.
* **Type ⟨1, 2, 1⟩** (`agents/codex-directed/RESULT4.md`): all 23 open; the agent reports that 365
  survives its full game with 9 pebbles. **Blocks, rainbow, bichromatic**
  (`agents/c-blocks/RESULT.md`): all eleven open, sixteen structural lemmas kernel-checked.
  **One missing factorization** (`agents/codex-factor/RESULT5.md`): 13 open after 1891.
* **Refinements** (`agents/opus-refine2/NOTES.md`): 677 of 2,351 searches of size 9 were run
  with a limit of 600 s, without a hit. No refinement with at most nine refined atoms exists
  now also for 1231 of ⟨1, 2, 1⟩ and 1804, 1884, 2747, 2752, 2934, 2967 of ⟨1, 4, 0⟩.
* **The sweep with 8 pebbles** finished no game: with about forty processes on twelve threads
  a game had 3.6 hours of processor time after six hours, and the games were stopped. The
  queue of Section 2(d) is unchanged.

### Tokens

Counted as in the section "Tokens": the coordinating session 24.8M (Fable 5.2), six Opus 5.5
agents 270.3M, nine Astra sessions 1,028.6M (6.2M output); 1.32 billion in all.

