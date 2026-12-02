/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2630.Base
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part51

/-!
# The refutation of $2630_{3013}$, part 52
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2630

open Cslib.RelationAlgebra

/-- The lemmas of part 52. -/
def lemmas52 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010210000120100001110, 0, 1, 4, 2, [0o00400040321, 0o10400043021], [0, 1]⟩,
   ⟨4, 0o311000030210000120100001110, 0, 1, 4, 2, [0o20100013042, 0o30400043021], [0, 1]⟩]

/-- The networks of the lemmas of part 52 are well formed and occur in no representation. -/
theorem dead52 : ∀ p ∈ lemmas52.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas51.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o432200040111000310110002110200021120), (5, 0o442200040111000410110002110200021120),
       (5, 0o112200010133000110410002340200023120), (5, 0o442200040131000410110002310200021120)])
    (CycleCode.dead_cons dead51 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2630
