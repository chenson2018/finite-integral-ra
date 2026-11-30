/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2750.Base

/-!
# The refutation of $2750_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2750

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o224410020244100220133004410310044330100113110, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o224410020244100220134004410310044330100114110, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o431240040214300320134001110310024330400434140, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o224440020244100220133004410310044330100413110, 0, 1, 2, 3, [], []⟩,
   ⟨6, 0o224440020244100220134004410310044330100414110, 0, 1, 2, 3, [], []⟩]

/-- The networks of the lemmas of part 0 are well formed and occur in no representation. -/
theorem dead0 : ∀ p ∈ lemmas0.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [])
    (refs :=
      [])
    (imports :=
      [])
    (CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2750
