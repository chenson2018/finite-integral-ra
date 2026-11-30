/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1053
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1053_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1053`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1053 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1053)⟩⟧ 0x16febd0fbb5e46b45c13dec645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1053_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1053 : ¬Representable (ComplexAlgebra ra1053) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o143000010430000330200004420, 0, 1, 3, 3, []⟩,
     ⟨5, 0o444200030411000330410003130400021130, 0, 1, 2, 3, [(0, [4, 5, 3, 1])]⟩,
     ⟨5, 0o333200040431000430110004410400021130, 0, 1, 2, 4, [(1, [5, 4, 2, 1])]⟩,
     ⟨5, 0o444200030411000330410003130300021140, 0, 1, 2, 3, [(2, [4, 5, 3, 1])]⟩,
     ⟨5, 0o333200040431000430110004410300021140, 0, 1, 2, 4, [(3, [5, 4, 2, 1])]⟩,
     ⟨5, 0o341100040133000310210001420400014130, 0, 1, 3, 2, [(3, [2, 4, 3, 0, 5])]⟩,
     ⟨5, 0o441100030144000310210001320300013140, 0, 1, 4, 2, [(3, [2, 4, 0, 3, 5])]⟩,
     ⟨5, 0o331100040133000410210001420400014130, 0, 1, 3, 2, [(3, [2, 4, 3, 0, 5])]⟩,
     ⟨5, 0o431100030144000410210001320300013140, 0, 1, 4, 2, [(3, [2, 4, 0, 3, 5])]⟩,
     ⟨4, 0o244000020110000310400003130, 0, 1, 4, 1, [(3, [1, 3, 2, 0, 4]), (7, [2, 4, 0, 1, 3]),
      (1, [1, 3, 2, 0, 4]), (5, [2, 4, 0, 1, 3])]⟩,
     ⟨4, 0o233000020110000410400004130, 0, 1, 1, 4, [(3, [0, 3, 2, 1, 4]), (7, [2, 4, 0, 1, 3]),
      (1, [0, 3, 2, 1, 4]), (5, [2, 4, 0, 1, 3])]⟩,
     ⟨3, 0o420000030100000210, 0, 1, 1, 3, [(1, [3, 1, 0, 2])]⟩,
     ⟨3, 0o320000040100000210, 0, 1, 1, 4, [(1, [1, 3, 0, 2])]⟩,
     ⟨2, 0o100000010, 0, 0, 2, 2, [(1, [0, 1, 2]), (0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
