/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2545
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2545_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2545`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2545 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2545)⟩⟧ 0x11339d031fde43bdfe11dee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2545_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2545 : ¬Representable (ComplexAlgebra ra2545) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o311000030110000110400001140, 0, 1, 1, 2, []⟩,
     ⟨4, 0o321000030210000220400001140, 0, 1, 1, 1, []⟩,
     ⟨4, 0o312000030210000120400002140, 0, 1, 1, 1, []⟩,
     ⟨5, 0o213300020441000140410003440200031120, 0, 1, 1, 3, []⟩,
     ⟨5, 0o113300010442000140410003440100032110, 0, 1, 1, 3, []⟩,
     ⟨5, 0o113400010442000140410003440100042110, 0, 1, 1, 3, []⟩,
     ⟨5, 0o414200040141000110330004430200021320, 0, 1, 1, 3, []⟩,
     ⟨5, 0o412400040114000110430002140200044320, 0, 1, 3, 1, []⟩,
     ⟨4, 0o442000040410000440100002110, 0, 1, 3, 1, [(7, [1, 2, 0, 4]), (7, [1, 2, 0, 4]),
      (7, [1, 2, 0, 4]), (5, [2, 3, 0, 4]), (6, [1, 3, 0, 4]), (4, [0, 3, 1, 2, 4]),
      (3, [0, 2, 1, 3, 4]), (6, [1, 3, 0, 4])]⟩,
     ⟨4, 0o344000030110000410400004140, 0, 1, 1, 2, [(4, [4, 3, 0, 1, 2]), (2, [4, 3, 2, 0, 1]),
      (3, [4, 3, 0, 1, 2]), (1, [3, 4, 2, 0, 1])]⟩,
     ⟨3, 0o410000040100000110, 0, 1, 2, 4, [(1, [0, 1, 2, 3])]⟩,
     ⟨3, 0o420000040100000210, 0, 1, 1, 4, [(2, [0, 1, 3, 2])]⟩,
     ⟨3, 0o430000040100000310, 0, 1, 1, 4, [(2, [1, 3, 0, 2])]⟩,
     ⟨2, 0o100000010, 0, 0, 4, 4, [(2, [1, 0, 2]), (1, [1, 0, 2]), (0, [1, 0, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
