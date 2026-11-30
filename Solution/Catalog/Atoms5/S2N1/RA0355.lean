/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0355
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $355_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra355`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra355 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra355)⟩⟧ 0x16df3d0fbada43b9bb135e7745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $355_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra355 : ¬Representable (ComplexAlgebra ra355) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o114200010231000120310003440100021110, 0, 1, 1, 2, []⟩,
     ⟨5, 0o114200010231000120310003440200021120, 0, 1, 1, 2, []⟩,
     ⟨5, 0o124200010142000210310003340100022110, 0, 1, 1, 2, []⟩,
     ⟨5, 0o114200010231000120310003440400021130, 0, 1, 1, 2, []⟩,
     ⟨5, 0o124200010142000210310003340200022120, 0, 1, 1, 2, []⟩,
     ⟨5, 0o124200010142000210310003340400022130, 0, 1, 1, 2, []⟩,
     ⟨5, 0o441300030231000320310001440200041120, 0, 1, 1, 2, []⟩,
     ⟨4, 0o231000020310000440300001140, 0, 1, 2, 1, [(6, [4, 1, 2, 3, 0]), (0, [0, 4, 2, 3, 1])]⟩,
     ⟨5, 0o211200020421000130210001220100021110, 0, 1, 3, 3, [(5, [3, 5, 0, 1, 4]),
      (7, [2, 5, 0, 4, 1]), (3, [3, 5, 0, 1, 4]), (7, [2, 5, 0, 4, 1]), (2, [3, 5, 0, 1, 4]),
      (6, [2, 5, 0, 4, 1]), (6, [2, 5, 0, 4, 1]), (5, [3, 5, 0, 1, 4]), (4, [2, 5, 0, 4, 1]),
      (2, [3, 5, 0, 1, 4])]⟩,
     ⟨5, 0o442100030211000320110002110200011120, 0, 1, 1, 3, [(8, [0, 5, 2, 3, 1])]⟩,
     ⟨4, 0o211000020110000110200001120, 0, 1, 1, 2, [(1, [0, 2, 3, 4, 1]), (1, [0, 3, 2, 4, 1]),
      (0, [0, 1, 2, 3, 4])]⟩,
     ⟨4, 0o212000020210000120100002110, 0, 1, 3, 3, [(8, [2, 4, 0, 1, 3]), (3, [1, 4, 0, 3]),
      (6, [2, 4, 0, 1, 3]), (3, [1, 4, 0, 3]), (5, [2, 4, 0, 1, 3])]⟩,
     ⟨3, 0o210000020100000110, 0, 1, 2, 1, [(1, [0, 3, 1, 2]), (0, [0, 1, 2, 3])]⟩,
     ⟨2, 0o100000010, 0, 1, 1, 2, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
