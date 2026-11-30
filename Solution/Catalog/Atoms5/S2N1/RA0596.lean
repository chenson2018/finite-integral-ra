/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0596
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $596_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra596`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra596 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra596)⟩⟧ 0x1afdb90fe9dc459dff139cf1c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $596_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra596 : ¬Representable (ComplexAlgebra ra596) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o344400040111000310110003110200031120, 0, 1, 1, 3, []⟩,
     ⟨5, 0o413200030231000120310004440400021130, 0, 1, 1, 4, []⟩,
     ⟨4, 0o231000020310000440400001130, 0, 1, 1, 4, [(1, [2, 3, 0, 4, 1])]⟩,
     ⟨5, 0o212300020131000110320002440200041220, 0, 1, 3, 4, [(1, [2, 5, 3, 4, 0])]⟩,
     ⟨4, 0o442000030110000310200002120, 0, 1, 3, 1, [(0, [4, 3, 2, 1, 0])]⟩,
     ⟨3, 0o210000020100000110, 0, 1, 3, 4, [(0, [2, 1, 0, 3]), (2, [0, 3, 1, 2])]⟩,
     ⟨2, 0o100000010, 0, 1, 1, 2, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
