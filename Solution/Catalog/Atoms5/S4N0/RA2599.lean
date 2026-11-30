/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2599
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2599_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2599`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2599 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2599)⟩⟧ 0x737bd033fde47bdfe13dee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2599_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2599 : ¬Representable (ComplexAlgebra ra2599) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o214300020331000130310004330100031110, 0, 1, 1, 4, []⟩,
     ⟨5, 0o214400020331000130310004330100041110, 0, 1, 1, 4, []⟩,
     ⟨5, 0o214300020331000130310004330200031120, 0, 1, 1, 4, []⟩,
     ⟨5, 0o114300010332000130310004330100032110, 0, 1, 1, 4, []⟩,
     ⟨5, 0o214400020331000130310004330200041120, 0, 1, 1, 4, []⟩,
     ⟨5, 0o114400010332000130310004330100042110, 0, 1, 1, 4, []⟩,
     ⟨5, 0o133200010143000310310003430200023120, 0, 1, 1, 4, []⟩,
     ⟨5, 0o133200010144000310310003430200024120, 0, 1, 1, 4, []⟩,
     ⟨4, 0o433000040110000310300003130, 0, 1, 1, 2, [(4, [4, 3, 0, 1, 2]), (1, [4, 3, 0, 2, 1]),
      (2, [4, 3, 0, 1, 2]), (0, [4, 3, 0, 2, 1])]⟩,
     ⟨4, 0o433000040210000320300003130, 0, 1, 1, 1, [(8, [4, 3, 0, 1, 2]), (6, [4, 3, 0, 1, 2]),
      (7, [4, 3, 0, 1, 2]), (4, [4, 3, 0, 1, 2])]⟩,
     ⟨3, 0o410000040300000130, 0, 1, 3, 3, [(1, [0, 3, 2, 1]), (0, [0, 3, 2, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 3, 4, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
