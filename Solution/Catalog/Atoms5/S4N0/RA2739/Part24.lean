/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2739.Base

/-!
# The refutation of $2739_{3013}$, part 24
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2739

open Cslib.RelationAlgebra

/-- The lemmas of part 24. -/
def lemmas24 : List CycleCode.ChunkLemma :=
  [⟨7, 0o332113030213310320311302130431013140140131310103131410, 0, 1, 2, 2, [], []⟩,
   ⟨7, 0o324141030312130230131304110314012330410411140101334110, 0, 1, 2, 2, [], []⟩]

/-- The networks of the lemmas of part 24 are well formed and occur in no representation. -/
theorem dead24 : ∀ p ∈ lemmas24.map (fun l => (l.n, l.code)), code.Good p :=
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

end RACatalog.S4N0.RA2739
