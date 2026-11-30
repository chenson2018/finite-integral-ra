/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S0N2.RA0040.Base
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part13

/-!
# The refutation of $40_{83}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S0N2.RA40

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨3, 0o220000010200000110, 0, 1, 2, 3, [0o00300003120, 0o10200001320], [0, 1]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o311000040120000220200002110), (4, 0o412000030410000230200001210)])
    (CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S0N2.RA40
