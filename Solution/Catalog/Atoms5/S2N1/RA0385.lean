/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0385
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $385_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra385`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra385 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra385)⟩⟧ 0x16ff3d0fbbda47b9ba135e66c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $385_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra385 : ¬Representable (ComplexAlgebra ra385) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o214400020441000130410003330300031140, 0, 1, 2, 3, []⟩,
     ⟨5, 0o344200040114000310410003130400023130, 0, 1, 2, 3, []⟩,
     ⟨4, 0o314000040110000110400003130, 0, 1, 2, 3, [(0, [0, 3, 2, 1, 4])]⟩,
     ⟨5, 0o412200030112000110320002140300022240, 0, 1, 1, 3, [(2, [2, 5, 3, 4, 1])]⟩,
     ⟨4, 0o222000020110000210400002130, 0, 1, 1, 2, [(0, [3, 4, 2, 0, 1])]⟩,
     ⟨4, 0o123000010210000220400004130, 0, 1, 1, 1, [(2, [4, 2, 0, 3])]⟩,
     ⟨4, 0o214000020410000130100003110, 0, 1, 4, 3, [(3, [4, 0, 2, 1]), (3, [4, 1, 3, 0]),
      (5, [0, 4, 1, 2, 3])]⟩,
     ⟨3, 0o220000020100000210, 0, 1, 1, 4, [(2, [1, 3, 0, 2]), (1, [3, 2, 0, 1])]⟩,
     ⟨3, 0o210000020400000130, 0, 1, 1, 1, [(1, [0, 3, 2, 1])]⟩,
     ⟨2, 0o100000010, 0, 0, 2, 2, [(1, [0, 1, 2]), (0, [1, 2, 0])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
