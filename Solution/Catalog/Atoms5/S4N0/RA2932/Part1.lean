/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2932.Base

/-!
# The refutation of $2932_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2932

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨6, 0o414140040211400120441004140410011440200441120, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o212140020414100140241002120310014430200411120, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o443140040144100410241003420310014430200411120, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o414140040414100140214004120310014130200414120, 0, 1, 3, 3, [], []⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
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

end RACatalog.S4N0.RA2932
