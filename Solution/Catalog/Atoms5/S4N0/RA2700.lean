/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2700
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2700_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2700`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2700 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2700)⟩⟧ 0x1db69d0b1f5e46b43f11def7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2700_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2700 : ¬Representable (ComplexAlgebra ra2700) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o334200030241000320410004440300021130, 0, 1, 4, 4, []⟩,
     ⟨5, 0o434200040241000320410004440300021130, 0, 1, 4, 4, []⟩,
     ⟨5, 0o224300020134000210430004340400034340, 0, 1, 4, 4, []⟩,
     ⟨5, 0o244300020343000430210004420400033140, 0, 1, 4, 4, []⟩,
     ⟨5, 0o244400020144000410320004430400044240, 0, 1, 3, 4, []⟩,
     ⟨5, 0o444400040443000440320004430400043240, 0, 1, 2, 4, []⟩,
     ⟨4, 0o444000040320000430300004230, 0, 1, 2, 4, [(3, [1, 3, 2, 4, 0])]⟩,
     ⟨4, 0o444000040440000440200004420, 0, 1, 1, 4, [(2, [2, 3, 4, 0, 1]), (2, [3, 2, 4, 0, 1])]⟩,
     ⟨5, 0o434200040241000320410004440100021110, 0, 1, 3, 4, [(2, [2, 5, 3, 4, 1]),
      (6, [0, 5, 2, 3, 4])]⟩,
     ⟨5, 0o413200040241000120410003440300021130, 0, 1, 2, 4, [(8, [0, 1, 2, 3, 5]),
      (7, [0, 1, 3, 2, 5])]⟩,
     ⟨5, 0o434300040241000320410004440200031120, 0, 1, 4, 4, [(6, [2, 1, 0, 4, 5])]⟩,
     ⟨5, 0o443200040241000420410003440300021130, 0, 1, 2, 4, [(10, [0, 1, 2, 3, 5])]⟩,
     ⟨4, 0o241000020410000440100001110, 0, 1, 2, 4, [(5, [2, 4, 3, 1]), (3, [0, 1, 2, 3, 4]),
      (3, [0, 1, 3, 2, 4]), (4, [2, 3, 1, 4])]⟩,
     ⟨4, 0o241000020410000440200001120, 0, 1, 3, 4, [(6, [2, 4, 3, 1]), (2, [0, 1, 2, 3, 4]),
      (2, [0, 1, 3, 2, 4]), (5, [2, 3, 1, 4])]⟩,
     ⟨4, 0o443000040210000420100003110, 0, 1, 2, 4, [(4, [0, 3, 2, 1, 4]), (12, [0, 3, 2, 1, 4]),
      (2, [0, 3, 1, 2, 4]), (6, [1, 2, 3, 4])]⟩,
     ⟨3, 0o110000010200000120, 0, 1, 4, 4, [(2, [2, 3, 0, 1]), (1, [2, 3, 0, 1]),
      (0, [2, 0, 1, 3])]⟩,
     ⟨2, 0o100000010, 0, 1, 1, 2, [(0, [1, 2, 0])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
