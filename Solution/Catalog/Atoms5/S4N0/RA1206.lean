/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1206
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1206_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1206`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1206 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1206)⟩⟧ 0xd959d090cde458dbf11def7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1206_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1206 : ¬Representable (ComplexAlgebra ra1206) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o224200020341000230410004440100021110, 0, 1, 3, 4, []⟩,
     ⟨5, 0o224200020341000230410004440200021120, 0, 1, 4, 4, []⟩,
     ⟨4, 0o341000030410000440100001110, 0, 1, 2, 4, [(1, [0, 1, 2, 3, 4])]⟩,
     ⟨4, 0o341000030410000440200001120, 0, 1, 2, 4, [(1, [0, 1, 2, 3, 4])]⟩,
     ⟨4, 0o434000040430000340100004310, 0, 1, 1, 3, [(1, [4, 3, 0, 2])]⟩,
     ⟨4, 0o344000030440000440300004430, 0, 1, 1, 1, [(2, [4, 2, 0, 1]), (2, [4, 2, 0, 1]),
      (2, [4, 2, 0, 1]), (1, [4, 2, 0, 1]), (1, [4, 2, 0, 1]), (2, [4, 3, 0, 1])]⟩,
     ⟨3, 0o430000040400000340, 0, 1, 4, 3, [(1, [2, 3, 0, 1]), (0, [0, 2, 1, 3])]⟩,
     ⟨2, 0o300000030, 0, 1, 4, 4, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 3, 3, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
