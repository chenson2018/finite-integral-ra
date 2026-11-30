/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part29

/-!
# The refutation of $1803_{3013}$, part 30
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 30. -/
def lemmas30 : List CycleCode.ChunkLemma :=
  [⟨5, 0o113100010121000110210003220200011120, 0, 1, 1, 4, [0o00500532014], [0]⟩,
   ⟨5, 0o114100010121000110210004220300011130, 0, 1, 1, 3, [0o10400451032], [0]⟩]

/-- The networks of the lemmas of part 30 are well formed and occur in no representation. -/
theorem dead30 : ∀ p ∈ lemmas30.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas29.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(6, 0o111410010112100110121001110210042220300111130),
       (6, 0o141110010311100430322001130110011210100112110)])
    (CycleCode.dead_cons dead29 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
