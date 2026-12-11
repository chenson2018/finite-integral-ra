/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2583
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2592
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2601
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2603
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2604

/-!
# The refutation of $1891_{3013}$, part 2605
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2605. -/
def lemmas2605 : List CycleCode.ChunkLemma :=
  [⟨6, 0o443430040113400410333003130440043340100343410, 0, 1, 3, 2, [0o01502645310,
    0o10503652410, 0o21505621034, 0o31202014635, 0o41606453210, 0o50502635401], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 2605 are well formed and occur in no representation. -/
theorem dead2605 : ∀ p ∈ lemmas2605.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2583.map (fun l => (l.n, l.code)),
       lemmas2592.map (fun l => (l.n, l.code)),
       lemmas2601.map (fun l => (l.n, l.code)),
       lemmas2603.map (fun l => (l.n, l.code)),
       lemmas2604.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 3), (2, 1), (0, 4), (3, 0), (1, 8), (4, 3)])
    (imports :=
      [(7, 0o114433010411240140314304130334041130440324340103434410),
       (7, 0o143133010413230440344303130144013410340324430103334410),
       (7, 0o143433010124240410334103230144044310430324440103414310),
       (7, 0o331144030134440310424301340413014240230444120304433330),
       (7, 0o411324040311430130343401130444031440330243430104344310),
       (7, 0o433144040143320310413303440434013140430433340104234310)])
    (CycleCode.dead_cons dead2583 <|
      CycleCode.dead_cons dead2592 <|
      CycleCode.dead_cons dead2601 <|
      CycleCode.dead_cons dead2603 <|
      CycleCode.dead_cons dead2604 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
