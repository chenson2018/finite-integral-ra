/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part30

/-!
# The refutation of $1803_{3013}$, part 31
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 31. -/
def lemmas31 : List CycleCode.ChunkLemma :=
  [⟨4, 0o121000010210000220200001120, 0, 1, 1, 3, [0o00400043210], [0]⟩,
   ⟨4, 0o131000010210000320200001120, 0, 1, 1, 4, [0o10400042013], [0]⟩,
   ⟨4, 0o141000010210000420200001120, 0, 1, 1, 3, [0o10000032014], [0]⟩]

/-- The networks of the lemmas of part 31 are well formed and occur in no representation. -/
theorem dead31 : ∀ p ∈ lemmas31.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas30.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(5, 0o113100010121000110210003220200011120), (5, 0o114100010121000110210004220300011130)])
    (CycleCode.dead_cons dead30 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
