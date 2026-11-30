/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1838
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1838_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1838`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1838 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1838)⟩⟧ 0x1fd5b90d55d6459dbf1396f3c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1838_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1838 : ¬Representable (ComplexAlgebra ra1838) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o223000020320000230200003220, 0, 1, 3, 3, []⟩,
     ⟨5, 0o323200030141000210310003430200021120, 0, 1, 3, 3, []⟩,
     ⟨5, 0o223200020113000210210003120200023120, 0, 1, 3, 3, []⟩,
     ⟨5, 0o313300030122000110420003240400032240, 0, 1, 4, 3, []⟩,
     ⟨5, 0o224300020143000210420004440400033240, 0, 1, 3, 3, []⟩,
     ⟨5, 0o324300030134000210420004340400034240, 0, 1, 3, 3, []⟩,
     ⟨5, 0o424300040143000210420004440400033240, 0, 1, 3, 3, []⟩,
     ⟨4, 0o444000040320000430200004220, 0, 1, 1, 3, [(2, [1, 3, 0, 4, 2]), (1, [2, 3, 0, 4, 1]),
      (0, [1, 3, 0, 4, 2])]⟩,
     ⟨5, 0o312100030111000110210002120300011130, 0, 1, 4, 3, [(5, [4, 1, 2, 3, 5]),
      (6, [2, 5, 4, 0, 1]), (6, [2, 5, 4, 0, 1]), (6, [4, 5, 2, 0, 1])]⟩,
     ⟨5, 0o312100030121000110210002220300011130, 0, 1, 4, 3, [(8, [3, 1, 5, 4]),
      (7, [2, 5, 4, 0, 1]), (7, [2, 5, 3, 0, 1]), (7, [3, 5, 2, 0, 1])]⟩,
     ⟨5, 0o321100030121000210210001220300011130, 0, 1, 4, 3, [(8, [2, 5, 3, 0, 1]),
      (8, [3, 5, 2, 0, 1])]⟩,
     ⟨5, 0o414200040221000120310004230200021120, 0, 1, 3, 3, [(7, [1, 4, 3, 0, 5]),
      (7, [1, 4, 3, 0, 5])]⟩,
     ⟨5, 0o321200030321000230210001220400021140, 0, 1, 4, 4, [(7, [3, 5, 1, 4, 2])]⟩,
     ⟨4, 0o232000020110000310100002110, 0, 1, 3, 1, [(4, [1, 3, 2, 4, 0]), (3, [1, 3, 2, 0, 4]),
      (2, [1, 3, 2, 0, 4])]⟩,
     ⟨4, 0o132000010210000320200002120, 0, 1, 4, 4, [(2, [2, 1, 3, 0, 4]), (6, [0, 3, 1, 4]),
      (6, [0, 3, 1, 4])]⟩,
     ⟨4, 0o322000030310000230100002110, 0, 1, 4, 2, [(2, [0, 4, 1, 2, 3]), (11, [3, 4, 0, 1, 2])]⟩,
     ⟨3, 0o210000020200000120, 0, 1, 1, 3, [(2, [0, 3, 2, 1]), (1, [2, 1, 0, 3]),
      (0, [0, 2, 3, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 2, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
