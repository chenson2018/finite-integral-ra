/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1318
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1318_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1318`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1318 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1318)⟩⟧ 0x1f95b90915d6459dff1396f3c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1318_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1318 : ¬Representable (ComplexAlgebra ra1318) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o442000040420000440200002220, 0, 1, 3, 3, []⟩,
     ⟨5, 0o414200040241000120410004440200021120, 0, 1, 1, 3, []⟩,
     ⟨5, 0o414200040241000120410004440400021140, 0, 1, 1, 3, []⟩,
     ⟨5, 0o314400030141000110420004440200041220, 0, 1, 1, 3, []⟩,
     ⟨5, 0o414200040341000130410004440400021140, 0, 1, 1, 3, []⟩,
     ⟨5, 0o414300040341000130410004440400031140, 0, 1, 1, 3, []⟩,
     ⟨5, 0o444200040312000430410004140200022120, 0, 1, 3, 3, []⟩,
     ⟨4, 0o412000040310000130100002110, 0, 1, 4, 4, [(3, [3, 4, 0, 1, 2]), (2, [0, 4, 1, 2, 3])]⟩,
     ⟨4, 0o413000040310000130100003110, 0, 1, 4, 4, [(2, [0, 4, 1, 2, 3])]⟩,
     ⟨4, 0o444000040110000410300004130, 0, 1, 1, 4, [(5, [4, 3, 2, 0, 1]), (4, [2, 3, 0, 1, 4]),
      (3, [2, 3, 0, 1, 4])]⟩,
     ⟨4, 0o442000040420000440100002210, 0, 1, 2, 3, [(3, [0, 2, 1, 4, 3]), (3, [0, 3, 1, 4, 2]),
      (9, [0, 2, 3, 4])]⟩,
     ⟨4, 0o444000040410000440200004120, 0, 1, 1, 1, [(9, [4, 3, 0, 1, 2]), (8, [0, 3, 4, 2, 1]),
      (6, [0, 3, 4, 2, 1])]⟩,
     ⟨3, 0o210000020400000140, 0, 1, 4, 4, [(1, [2, 0, 1, 3]), (0, [2, 1, 0, 3])]⟩,
     ⟨3, 0o410000040300000130, 0, 1, 1, 1, [(5, [3, 0, 1, 2]), (4, [0, 3, 2, 1])]⟩,
     ⟨3, 0o440000040100000410, 0, 1, 1, 3, [(4, [1, 3, 0, 2])]⟩,
     ⟨2, 0o100000010, 0, 0, 4, 4, [(2, [0, 2, 1]), (1, [1, 2, 0]), (0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
