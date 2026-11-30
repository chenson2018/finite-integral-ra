/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2845.Base
public import Solution.Catalog.Atoms5.S4N0.RA2845.Part11

/-!
# The refutation of $2845_{3013}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2845

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨2, 0o100000010, 0, 1, 1, 1, [0o00200000210], [0]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(3, 0o110000010100000110)])
    (CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2845
