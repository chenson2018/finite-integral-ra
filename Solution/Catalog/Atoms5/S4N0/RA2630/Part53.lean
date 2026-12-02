/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2630.Base
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part52

/-!
# The refutation of $2630_{3013}$, part 53
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2630

open Cslib.RelationAlgebra

/-- The lemmas of part 53. -/
def lemmas53 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 2, [0o00200002310, 0o10200002310], [0, 1]⟩]

/-- The networks of the lemmas of part 53 are well formed and occur in no representation. -/
theorem dead53 : ∀ p ∈ lemmas53.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas52.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o111000010210000120100001110), (4, 0o311000030210000120100001110)])
    (CycleCode.dead_cons dead52 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2630
