/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1842.Base
public import Solution.Catalog.Atoms5.S4N0.RA1842.Part4

/-!
# The refutation of $1842_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1842

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010110000110300001130, 0, 1, 1, 4, [0o00300014302, 0o10100001243, 0o10100001342],
    [0, 1, 2]⟩,
   ⟨4, 0o131000010110000310200001120, 0, 1, 1, 4, [0o20000023014, 0o30300024013, 0o10300024013],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o413100040212000120110003110100012110), (5, 0o311100030141000110210001420300011130),
       (5, 0o111200010131000110210001320400021140), (5, 0o211100020143000110210001420300013130)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1842
