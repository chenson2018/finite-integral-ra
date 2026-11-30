/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1636
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1636_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1636`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1636 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1636)⟩⟧ 0x1f95bd0935d6459dfe13d6e6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1636_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1636 : ¬Representable (ComplexAlgebra ra1636) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o124000010310000230200004120, 0, 1, 3, 3, []⟩,
     ⟨4, 0o232000020320000330100002210, 0, 1, 3, 4, []⟩,
     ⟨4, 0o243000020430000440100003310, 0, 1, 2, 3, []⟩,
     ⟨4, 0o242000020420000440200002220, 0, 1, 3, 3, []⟩,
     ⟨5, 0o342200030133000410210002320200023120, 0, 1, 1, 3, []⟩,
     ⟨5, 0o232400020322000330210002220200042120, 0, 1, 3, 1, []⟩,
     ⟨4, 0o133000010420000340200003220, 0, 1, 2, 2, [(4, [4, 3, 0, 1]), (1, [4, 0, 2, 3, 1]),
      (0, [2, 4, 3, 0, 1]), (4, [2, 3, 0, 4]), (5, [2, 0, 3, 4]), (2, [0, 2, 1, 4]),
      (3, [3, 2, 1, 4])]⟩,
     ⟨3, 0o320000030100000210, 0, 1, 4, 3, [(0, [2, 3, 0, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 3, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
