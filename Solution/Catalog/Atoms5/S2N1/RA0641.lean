/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0641
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $641_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra641`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra641 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra641)⟩⟧ 0x1add9d0ee8de419dff13d6f745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $641_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra641 : ¬Representable (ComplexAlgebra ra641) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o124000010420000230100003210, 0, 1, 4, 3, []⟩,
     ⟨5, 0o434100030421000430110003210300011140, 0, 1, 1, 3, []⟩,
     ⟨5, 0o233300020233000420310004440300044140, 0, 1, 3, 3, []⟩,
     ⟨4, 0o332000040110000410400002130, 0, 1, 4, 4, [(1, [2, 3, 4, 0, 1]), (2, [3, 4, 0, 2])]⟩,
     ⟨4, 0o434000030320000440100003210, 0, 1, 4, 3, [(1, [1, 3, 0, 2, 4])]⟩,
     ⟨3, 0o410000030200000120, 0, 1, 3, 4, [(1, [0, 3, 2, 1]), (0, [0, 2, 1, 3])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 3, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
