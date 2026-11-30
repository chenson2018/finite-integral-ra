/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1828
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1828_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1828`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1828 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1828)⟩⟧ 0x1fd5b90d75d6459ddd1396d3c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1828_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1828 : ¬Representable (ComplexAlgebra ra1828) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o132200010233000320110002310200023120, 0, 1, 1, 4, []⟩,
     ⟨5, 0o132200010233000320110002310300023130, 0, 1, 1, 4, []⟩,
     ⟨5, 0o321400030123000210320001230200043220, 0, 1, 1, 1, []⟩,
     ⟨5, 0o312300030232000120320002330100032210, 0, 1, 1, 3, [(1, [1, 5, 0, 2, 4])]⟩,
     ⟨5, 0o212300020332000130320002330100032210, 0, 1, 1, 2, [(3, [1, 5, 0, 2, 4])]⟩,
     ⟨5, 0o211300020131000110110001310200031120, 0, 1, 2, 3, [(3, [1, 5, 4, 3, 0]),
      (0, [0, 3, 1, 5, 4]), (0, [0, 3, 1, 5, 4]), (2, [5, 0, 4, 1, 3])]⟩,
     ⟨5, 0o421300040141000210310001430200031120, 0, 1, 2, 2, [(5, [0, 5, 2, 4, 1]),
      (2, [0, 2, 1, 5, 4]), (5, [1, 5, 4, 2, 0]), (2, [0, 2, 1, 5, 4])]⟩,
     ⟨5, 0o232200020133000310220002320200023220, 0, 1, 1, 3, [(3, [2, 3, 0, 1, 5])]⟩,
     ⟨5, 0o323200030123000210320003230200023220, 0, 1, 1, 3, [(4, [2, 3, 0, 4, 5])]⟩,
     ⟨4, 0o123000010320000230100003210, 0, 1, 1, 1, [(3, [0, 2, 4, 1, 3]), (2, [0, 2, 1, 4, 3])]⟩,
     ⟨4, 0o123000010320000230200003220, 0, 1, 2, 2, [(2, [0, 4, 2, 3, 1]), (2, [1, 4, 3, 2, 0])]⟩,
     ⟨4, 0o123000010320000230300003230, 0, 1, 2, 2, [(2, [4, 1, 2, 3, 0]), (2, [4, 0, 3, 2, 1])]⟩,
     ⟨3, 0o320000030100000210, 0, 1, 3, 2, [(2, [0, 1, 2, 3]), (1, [2, 3, 0, 1]),
      (0, [2, 3, 0, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 3, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
