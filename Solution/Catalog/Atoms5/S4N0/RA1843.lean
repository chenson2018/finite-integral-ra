/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1843
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1843_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1843`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1843 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1843)⟩⟧ 0x1fd5b90d75d6459dff1396f345041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1843_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1843 : ¬Representable (ComplexAlgebra ra1843) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o421300040231000220310001330200031120, 0, 1, 1, 4, []⟩,
     ⟨5, 0o421300040231000220310001330400031140, 0, 1, 1, 4, []⟩,
     ⟨5, 0o144200010442000440210004420200022120, 0, 1, 3, 3, []⟩,
     ⟨5, 0o323400030233000220310003330400043140, 0, 1, 1, 4, []⟩,
     ⟨5, 0o441400040242000420410001440200042120, 0, 1, 3, 1, []⟩,
     ⟨5, 0o441400040242000420410001440400042140, 0, 1, 3, 1, []⟩,
     ⟨4, 0o144000010440000440200004420, 0, 1, 1, 2, [(3, [4, 1, 0, 2, 3]), (1, [4, 2, 0, 1, 3]),
      (1, [4, 3, 0, 1, 2]), (0, [0, 2, 4, 1, 3])]⟩,
     ⟨5, 0o344200030342000430110004410200022120, 0, 1, 3, 3, [(6, [2, 5, 0, 1, 3]),
      (5, [2, 5, 0, 1, 3]), (3, [2, 5, 0, 3, 4])]⟩,
     ⟨4, 0o434000040410000340300004130, 0, 1, 1, 2, [(0, [4, 2, 0, 1, 3])]⟩,
     ⟨4, 0o144000010440000440300004430, 0, 1, 2, 3, [(2, [0, 4, 2, 3])]⟩,
     ⟨3, 0o410000040400000140, 0, 1, 4, 3, [(1, [2, 3, 0, 1]), (0, [1, 3, 0, 2])]⟩,
     ⟨2, 0o100000010, 0, 1, 4, 4, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
