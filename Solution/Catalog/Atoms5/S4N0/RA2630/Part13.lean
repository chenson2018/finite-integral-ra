/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2630.Base
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part12

/-!
# The refutation of $2630_{3013}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2630

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨4, 0o141000010410000440300001130, 0, 1, 1, 1, [0o00200003410, 0o00200002410, 0o10300004320],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 3), (0, 0)])
    (imports :=
      [(4, 0o341000030110000410300001130), (4, 0o331000030110000310100001110)])
    (CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2630
