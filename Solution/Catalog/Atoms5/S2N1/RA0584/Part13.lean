/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base

/-!
# The refutation of $584_{1316}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨7, 0o413113030213210120411204130321014140120121210304121240, 0, 1, 3, 3, [], []⟩,
   ⟨7, 0o131431010214210420311201140421033130120421210401121230, 0, 1, 4, 4, [], []⟩,
   ⟨7, 0o141314010312120340413101130312042140310114140303212140, 0, 1, 4, 2, [], []⟩,
   ⟨7, 0o314114040412210130311203140421012130120121210303121240, 0, 1, 4, 4, [], []⟩,
   ⟨7, 0o141331010412210330311201140421042130120421210301121240, 0, 1, 4, 4, [], []⟩,
   ⟨7, 0o314141040412130130312103140413012130210312120201414120, 0, 1, 2, 3, [], []⟩,
   ⟨7, 0o141313010412120330314101140412042130410113130404212130, 0, 1, 3, 2, [], []⟩,
   ⟨7, 0o413141030412130130312104140413012130210312120201414120, 0, 1, 2, 3, [], []⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [])
    (refs :=
      [])
    (imports :=
      [])
    (CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
