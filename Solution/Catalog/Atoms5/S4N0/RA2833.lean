/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2833
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2833_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2833`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2833 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2833)⟩⟧ 0x1fb6bd0b3fdc46bcfe13dce4c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2833_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2833 : ¬Representable (ComplexAlgebra ra2833) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o233200020242000320110003410400022140, 0, 1, 1, 3, []⟩,
     ⟨5, 0o233200020243000320110003410400023140, 0, 1, 1, 3, []⟩,
     ⟨5, 0o144200010124000410210004220300024130, 0, 1, 2, 2, [(1, [2, 4, 3, 1, 5])]⟩,
     ⟨5, 0o323200030411000240210003120400021140, 0, 1, 2, 1, [(2, [5, 3, 1, 2, 4]),
      (1, [5, 3, 1, 2, 4])]⟩,
     ⟨5, 0o141200010242000420110001410400022140, 0, 1, 2, 3, [(3, [3, 1, 4, 0, 5]),
      (3, [0, 1, 2, 3, 5])]⟩,
     ⟨4, 0o232000020110000310400002140, 0, 1, 2, 1, [(1, [2, 4, 0, 1, 3])]⟩,
     ⟨4, 0o212000020210000120400002140, 0, 1, 1, 1, [(1, [2, 4, 0, 3, 1])]⟩,
     ⟨5, 0o322400030242000220110002410400042140, 0, 1, 1, 2, [(2, [1, 0, 2, 4, 5]),
      (4, [5, 3, 0, 2, 1]), (2, [1, 0, 2, 4, 5])]⟩,
     ⟨5, 0o243100020124000410210003220400014140, 0, 1, 3, 2, [(4, [2, 4, 3, 0, 5]),
      (7, [3, 0, 2, 1, 5])]⟩,
     ⟨4, 0o242000020410000440100002110, 0, 1, 2, 2, [(3, [1, 2, 0, 4]), (3, [1, 2, 0, 4]),
      (2, [2, 4, 0, 3]), (1, [2, 1, 0, 3, 4])]⟩,
     ⟨4, 0o342000030410000440100002110, 0, 1, 2, 2, [(4, [1, 2, 0, 4]), (4, [1, 2, 0, 4]),
      (3, [1, 3, 0, 4])]⟩,
     ⟨4, 0o232000020210000320400002140, 0, 1, 1, 1, [(5, [2, 4, 0, 3]), (2, [4, 3, 0, 2, 1])]⟩,
     ⟨3, 0o220000020100000210, 0, 1, 1, 4, [(6, [1, 3, 0, 2]), (2, [0, 3, 1, 2])]⟩,
     ⟨3, 0o320000030100000210, 0, 1, 1, 4, [(7, [3, 1, 0, 2]), (2, [0, 3, 1, 2])]⟩,
     ⟨3, 0o420000040100000210, 0, 1, 2, 2, [(7, [1, 2, 0, 3]), (2, [1, 2, 0, 3])]⟩,
     ⟨2, 0o100000010, 0, 0, 2, 2, [(2, [0, 1, 2]), (1, [0, 1, 2]), (0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
