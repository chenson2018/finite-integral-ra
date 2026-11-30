/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2818
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2818_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2818`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2818 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2818)⟩⟧ 0x1db69d0b1fde46bcff11def745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2818_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2818 : ¬Representable (ComplexAlgebra ra2818) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o132000010320000330100002210, 0, 1, 4, 3, []⟩,
     ⟨4, 0o132000010320000330200002220, 0, 1, 4, 3, []⟩,
     ⟨4, 0o132000010320000330400002240, 0, 1, 4, 3, []⟩,
     ⟨5, 0o113400010442000140310003430100042110, 0, 1, 2, 3, []⟩,
     ⟨5, 0o144200010134000410310004330400024140, 0, 1, 2, 3, []⟩,
     ⟨5, 0o412400040133000110430002340100043310, 0, 1, 3, 2, []⟩,
     ⟨4, 0o343000030410000440100003110, 0, 1, 4, 2, [(2, [4, 3, 2, 1, 0]), (1, [1, 3, 0, 2, 4]),
      (0, [3, 4, 0, 2, 1])]⟩,
     ⟨4, 0o132000010320000330300002230, 0, 1, 4, 4, [(0, [2, 4, 3, 1]), (0, [3, 4, 2, 1])]⟩,
     ⟨3, 0o220000020100000210, 0, 1, 3, 3, [(7, [2, 3, 0, 1]), (6, [2, 3, 0, 1]),
      (0, [2, 3, 0, 1]), (5, [2, 3, 0, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 2, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
