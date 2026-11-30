/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0373
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $373_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra373`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra373 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra373)⟩⟧ 0x16fb3d0dbbda47a9fb135e7745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $373_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra373 : ¬Representable (ComplexAlgebra ra373) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o241000020110000310400001130, 0, 1, 4, 2, []⟩,
     ⟨5, 0o231400020241000420210001320400031130, 0, 1, 4, 2, []⟩,
     ⟨4, 0o123000010320000240200004220, 0, 1, 1, 1, [(1, [4, 3, 2, 0]), (1, [4, 2, 3, 1]),
      (0, [4, 2, 0, 1, 3])]⟩,
     ⟨3, 0o420000030100000210, 0, 1, 3, 2, [(0, [2, 3, 0, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 4, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
