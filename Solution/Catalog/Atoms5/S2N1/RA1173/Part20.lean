/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part19

/-!
# The refutation of $1173_{1316}$, part 20
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 20. -/
def lemmas20 : List CycleCode.ChunkLemma :=
  [⟨4, 0o143000010430000330400004430, 0, 1, 2, 2, [0o00200023410, 0o00200032410], [0, 1]⟩]

/-- The networks of the lemmas of part 20 are well formed and occur in no representation. -/
theorem dead20 : ∀ p ∈ lemmas20.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas19.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(5, 0o114300010243000120220003320400044230)])
    (CycleCode.dead_cons dead19 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
