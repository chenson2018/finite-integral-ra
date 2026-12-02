/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1175.Base
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part13

/-!
# The refutation of $1175_{1316}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1175

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨4, 0o222000020220000220400002230, 0, 1, 1, 2, [0o00000032014, 0o00000023014], [0, 1]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(5, 0o222400020223000220310002240200034120)])
    (CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1175
