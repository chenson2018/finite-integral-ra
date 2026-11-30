/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0583.Base
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part17

/-!
# The refutation of $583_{1316}$, part 18
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA583

open Cslib.RelationAlgebra

/-- The lemmas of part 18. -/
def lemmas18 : List CycleCode.ChunkLemma :=
  [⟨4, 0o121000010210000220200001120, 0, 1, 1, 3, [0o00000032014], [0]⟩,
   ⟨4, 0o121000010210000220400001130, 0, 1, 2, 3, [0o10100010342, 0o20300024103, 0o20300034102,
    0o30300034102], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 18 are well formed and occur in no representation. -/
theorem dead18 : ∀ p ∈ lemmas18.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas17.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o112100010121000110210002220400011130), (5, 0o424200030121000210210003220200021120),
       (5, 0o221100020323000240420001230100014210), (5, 0o421100030323000240420001230100014210)])
    (CycleCode.dead_cons dead17 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA583
