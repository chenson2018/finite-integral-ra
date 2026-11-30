/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1651
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1651_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1651`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1651 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1651)⟩⟧ 0xf95bd0935d6459dff13d6f745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1651_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1651 : ¬Representable (ComplexAlgebra ra1651) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o144000010320000430100004210, 0, 1, 3, 4, []⟩,
     ⟨4, 0o142000010420000440200002220, 0, 1, 3, 3, []⟩,
     ⟨5, 0o331100030241000320210001420400011140, 0, 1, 1, 3, []⟩,
     ⟨5, 0o114400010413000140410004140100043110, 0, 1, 4, 3, []⟩,
     ⟨4, 0o442000040110000410200002120, 0, 1, 3, 3, [(1, [2, 3, 0, 1, 4]), (3, [2, 1, 4, 3]),
      (3, [3, 4, 0, 2])]⟩,
     ⟨5, 0o313400030421000140210003220100041110, 0, 1, 4, 4, [(0, [2, 1, 0, 5]), (0, [2, 1, 0, 5]),
      (0, [2, 1, 0, 5]), (1, [3, 5, 0, 4, 2]), (0, [3, 1, 0, 5])]⟩,
     ⟨5, 0o131200010144000310210001420100024110, 0, 1, 3, 4, [(1, [2, 5, 3, 1]),
      (1, [2, 5, 3, 1])]⟩,
     ⟨5, 0o124300010142000210410004440400032140, 0, 1, 2, 2, [(2, [5, 3, 2, 1]), (2, [5, 3, 2, 1]),
      (2, [5, 0, 2, 1]), (2, [5, 0, 2, 1]), (2, [5, 2, 3, 1]), (2, [5, 3, 4, 1]), (5, [5, 1, 2, 3]),
      (5, [5, 1, 2, 0]), (5, [5, 1, 2, 0]), (2, [5, 4, 3, 1]), (2, [5, 3, 4, 1]), (5, [5, 1, 3, 4]),
      (2, [0, 3, 2, 5]), (2, [0, 3, 2, 5])]⟩,
     ⟨4, 0o312000030210000120100002110, 0, 1, 4, 4, [(1, [0, 1, 2, 4, 3]), (3, [3, 0, 1, 4]),
      (7, [1, 3, 2, 4]), (3, [2, 1, 0, 4]), (3, [2, 1, 0, 4]), (7, [0, 2, 3, 4]),
      (0, [2, 4, 0, 1, 3])]⟩,
     ⟨4, 0o132000010410000340100002110, 0, 1, 4, 3, [(3, [2, 3, 0, 4, 1]), (4, [3, 0, 2, 4])]⟩,
     ⟨3, 0o110000010200000120, 0, 1, 1, 3, [(1, [2, 0, 1, 3]), (0, [0, 3, 2, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 1, 2, [(0, [1, 2, 0])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
