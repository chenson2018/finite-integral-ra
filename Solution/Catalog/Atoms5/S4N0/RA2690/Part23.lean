/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2690.Base
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part22

/-!
# The refutation of $2690_{3013}$, part 23
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2690

open Cslib.RelationAlgebra

/-- The lemmas of part 23. -/
def lemmas23 : List CycleCode.ChunkLemma :=
  [⟨2, 0o100000010, 0, 1, 1, 3, [0o00100000021], [0]⟩]

/-- The networks of the lemmas of part 23 are well formed and occur in no representation. -/
theorem dead23 : ∀ p ∈ lemmas23.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas22.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(3, 0o110000010300000130)])
    (CycleCode.dead_cons dead22 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2690
