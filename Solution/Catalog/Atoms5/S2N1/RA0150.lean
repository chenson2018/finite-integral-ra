/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0150
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $150_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra150`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra150 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra150)⟩⟧ 0x12d9350da89a4109b2135a2645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $150_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra150 : ¬Representable (ComplexAlgebra ra150) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o134000010340000440100003310, 0, 1, 4, 4, []⟩,
     ⟨5, 0o131400010134000410310001440100033110, 0, 1, 4, 4, []⟩,
     ⟨5, 0o341400040431000330110001410400031130, 0, 1, 4, 1, [(0, [2, 1, 0, 3, 5]),
      (1, [5, 1, 0, 3]), (0, [5, 1, 3, 0, 2]), (1, [5, 1, 0, 3])]⟩,
     ⟨5, 0o131400010431000430110001410400031130, 0, 1, 1, 4, [(1, [0, 5, 2, 1, 4]),
      (2, [0, 5, 1, 4])]⟩,
     ⟨5, 0o331400040431000430110001410400031130, 0, 1, 1, 4, [(2, [0, 5, 2, 1, 4]),
      (3, [0, 5, 1, 4])]⟩,
     ⟨5, 0o331400040411000430310001140400031130, 0, 1, 1, 4, [(3, [0, 5, 3, 1, 4]),
      (4, [0, 5, 1, 4]), (3, [0, 3, 5, 4, 1]), (4, [0, 5, 1, 4])]⟩,
     ⟨4, 0o314000040310000140400003130, 0, 1, 1, 1, [(0, [0, 1, 2, 4, 3]), (1, [0, 1, 4, 2, 3]),
      (3, [0, 1, 4, 2, 3])]⟩,
     ⟨5, 0o141400010431000330110001410400031130, 0, 1, 4, 1, [(5, [2, 1, 0, 3, 5]),
      (1, [3, 1, 0, 4, 5]), (6, [5, 1, 0, 3]), (5, [5, 1, 3, 0, 2]), (6, [5, 1, 0, 3])]⟩,
     ⟨4, 0o431000030110000410400001130, 0, 1, 4, 1, [(6, [2, 1, 0, 3, 4]), (1, [3, 1, 0, 4]),
      (7, [4, 1, 0, 3]), (6, [4, 1, 3, 0, 2]), (7, [4, 1, 0, 3])]⟩,
     ⟨4, 0o411000030310000140400001130, 0, 1, 4, 1, [(5, [2, 1, 4, 0, 3]), (1, [2, 1, 4, 0, 3]),
      (2, [2, 1, 0, 4]), (2, [2, 1, 0, 4]), (8, [4, 1, 0, 2])]⟩,
     ⟨4, 0o411000030410000130400001130, 0, 1, 3, 1, [(6, [0, 4, 2, 3, 1]), (8, [0, 3, 2, 4, 1]),
      (3, [0, 4, 2, 1]), (3, [0, 4, 2, 1]), (9, [0, 2, 1, 4])]⟩,
     ⟨3, 0o110000010400000130, 0, 1, 1, 3, [(2, [0, 1, 2, 3]), (1, [0, 1, 3, 2])]⟩,
     ⟨3, 0o310000040400000130, 0, 1, 1, 1, [(2, [0, 1, 2, 3]), (3, [0, 1, 3, 2])]⟩,
     ⟨3, 0o410000030400000130, 0, 1, 1, 1, [(2, [0, 1, 2, 3]), (4, [3, 2, 0, 1])]⟩,
     ⟨2, 0o100000010, 0, 0, 3, 4, [(2, [0, 2, 1]), (1, [0, 2, 1]), (0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
