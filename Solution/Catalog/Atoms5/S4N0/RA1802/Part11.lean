/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1802.Base
public import Solution.Catalog.Atoms5.S4N0.RA1802.Part10

/-!
# The refutation of $1802_{3013}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1802

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨4, 0o121000010210000220200001120, 0, 1, 3, 3, [0o00100031240, 0o10300034012, 0o10300024013,
    0o20100031240], [0, 1, 2, 3]⟩,
   ⟨4, 0o131000010210000320200001120, 0, 1, 1, 4, [0o30400043210], [0]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o212100020232000120210002320300012130), (5, 0o312100030332000130210002320200012120),
       (5, 0o213100020232000120310003330300012130), (5, 0o114100010131000110210004320200011120)])
    (CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1802
