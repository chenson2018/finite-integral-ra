/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1175.Base
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part16

/-!
# The refutation of $1175_{1316}$, part 17
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1175

open Cslib.RelationAlgebra

/-- The lemmas of part 17. -/
def lemmas17 : List CycleCode.ChunkLemma :=
  [⟨1, 0o0, 0, 0, 2, 2, [0o00100000010], [0]⟩]

/-- The networks of the lemmas of part 17 are well formed and occur in no representation. -/
theorem dead17 : ∀ p ∈ lemmas17.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas16.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(2, 0o200000020)])
    (CycleCode.dead_cons dead16 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1175
