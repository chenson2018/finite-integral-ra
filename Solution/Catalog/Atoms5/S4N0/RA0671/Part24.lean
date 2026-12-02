/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA0671.Base
public import Solution.Catalog.Atoms5.S4N0.RA0671.Part7
public import Solution.Catalog.Atoms5.S4N0.RA0671.Part23

/-!
# The refutation of $671_{3013}$, part 24
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA671

open Cslib.RelationAlgebra

/-- The lemmas of part 24. -/
def lemmas24 : List CycleCode.ChunkLemma :=
  [⟨5, 0o442100040243000420420002440100013210, 0, 1, 4, 1, [0o00000421035, 0o10000320415,
    0o20000032145], [0, 1, 2]⟩,
   ⟨5, 0o442100040341000430410002440100011110, 0, 1, 4, 2, [0o31400053240, 0o40200324510], [0,
    1]⟩,
   ⟨5, 0o443100040243000420420003440100013210, 0, 1, 4, 1, [0o40000413025, 0o50000032145,
    0o60000032145], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 24 are well formed and occur in no representation. -/
theorem dead24 : ∀ p ∈ lemmas24.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (0, 0), (1, 3), (1, 4), (1, 5)])
    (imports :=
      [(6, 0o421410040422100240141001210340042430100111410),
       (6, 0o234410020244100320114004410220044120100114210),
       (6, 0o321140030244100220441001440210014420300411130),
       (5, 0o111400010241000120410001440100041110),
       (6, 0o341410030414100440321001130240044220100111410),
       (6, 0o321140030244100220441001440310014430200411120),
       (6, 0o321140030244100220441001440310014430300411130)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA671
