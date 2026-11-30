/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2650.Base
public import Solution.Catalog.Atoms5.S4N0.RA2650.Part11

/-!
# The refutation of $2650_{3013}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2650

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 2, [0o00300003120, 0o10300003120], [0, 1]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o211000020110000110100001110), (4, 0o241000020110000410100001110)])
    (CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2650
