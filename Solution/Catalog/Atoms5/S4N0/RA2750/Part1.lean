/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2750.Base
public import Solution.Catalog.Atoms5.S4N0.RA2750.Part0

/-!
# The refutation of $2750_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2750

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o111100010434000140420001340400014240, 0, 1, 2, 3, [0o00300205314, 0o10300205314], [0,
    1]⟩,
   ⟨5, 0o211300020134000110310001330400034140, 0, 1, 2, 3, [], []⟩,
   ⟨5, 0o412400040143000110310002430400043140, 0, 1, 2, 3, [0o20300405213], [0]⟩,
   ⟨5, 0o411100040424000140430001240400014340, 0, 1, 3, 2, [0o30300315204, 0o40300315204], [0,
    1]⟩,
   ⟨5, 0o211400020134000110310001330400044140, 0, 1, 2, 3, [], []⟩,
   ⟨5, 0o421100040113000210430001140400013340, 0, 1, 3, 2, [], []⟩,
   ⟨5, 0o244100020134000410310004330400014140, 0, 1, 2, 3, [], []⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)])
    (imports :=
      [(6, 0o224410020244100220133004410310044330100113110),
       (6, 0o224410020244100220134004410310044330100114110),
       (6, 0o431240040214300320134001110310024330400434140),
       (6, 0o224440020244100220133004410310044330100413110),
       (6, 0o224440020244100220134004410310044330100414110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2750
