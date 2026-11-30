/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0438
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $438_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra438`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra438 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra438)⟩⟧ 0x18fdad0fe1ce459dfe12cee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $438_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra438 : ¬Representable (ComplexAlgebra ra438) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o411000030310000140400001130, 0, 1, 4, 4, []⟩,
     ⟨4, 0o421000030310000240400001130, 0, 1, 4, 4, []⟩,
     ⟨4, 0o412000030310000140400002130, 0, 1, 4, 4, []⟩,
     ⟨4, 0o422000030310000240400002130, 0, 1, 4, 4, []⟩,
     ⟨5, 0o414400030111000110110003110400031130, 0, 1, 1, 2, [(3, [2, 5, 3, 4]), (2, [2, 5, 3, 4]),
      (3, [0, 4, 5, 2])]⟩,
     ⟨5, 0o414400030121000110210003220400031130, 0, 1, 1, 1, [(4, [2, 5, 3, 4]), (3, [2, 5, 3, 4]),
      (4, [0, 4, 5, 2])]⟩,
     ⟨4, 0o431000030310000440400001130, 0, 1, 1, 1, [(1, [2, 3, 4, 0, 1]), (5, [0, 1, 2, 4]),
      (5, [0, 1, 2, 4])]⟩,
     ⟨4, 0o432000030310000440400002130, 0, 1, 1, 1, [(1, [2, 3, 4, 0, 1]), (6, [0, 1, 2, 4]),
      (6, [0, 1, 2, 4])]⟩,
     ⟨3, 0o410000030100000110, 0, 1, 3, 4, [(7, [0, 3, 1, 2]), (6, [0, 3, 1, 2]),
      (1, [0, 3, 1, 2])]⟩,
     ⟨3, 0o420000030100000210, 0, 1, 3, 4, [(6, [0, 3, 1, 2]), (5, [0, 3, 1, 2]),
      (1, [0, 3, 1, 2])]⟩,
     ⟨3, 0o440000030100000310, 0, 1, 1, 3, [(3, [0, 2, 3, 1])]⟩,
     ⟨2, 0o100000010, 0, 0, 3, 4, [(2, [1, 0, 2]), (1, [1, 0, 2]), (0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
