/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1161
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1161_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1161`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1161 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1161)⟩⟧ 0x1edbbd0dfade43adfe13dee645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1161_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1161 : ¬Representable (ComplexAlgebra ra1161) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o422200030421000230210002220200021120, 0, 1, 1, 3, []⟩,
     ⟨5, 0o422200030421000230210002220400021130, 0, 1, 1, 3, []⟩,
     ⟨5, 0o342200040222000320210002220400022130, 0, 1, 1, 3, []⟩,
     ⟨4, 0o222000020210000220200002120, 0, 1, 1, 3, [(2, [0, 3, 2, 4, 1])]⟩,
     ⟨5, 0o422200030124000210210002220300023140, 0, 1, 1, 3, [(2, [3, 4, 2, 5, 1]),
      (1, [3, 4, 2, 1, 5])]⟩,
     ⟨4, 0o222000020310000240200002120, 0, 1, 1, 2, [(1, [0, 3, 4, 1]), (0, [4, 3, 0, 2, 1])]⟩,
     ⟨4, 0o222000020410000230200002120, 0, 1, 1, 2, [(2, [0, 3, 4, 1]), (1, [2, 1, 0, 4, 3])]⟩,
     ⟨3, 0o210000020200000120, 0, 1, 2, 2, [(3, [0, 1, 2, 3]), (1, [0, 3, 2, 1]),
      (0, [0, 3, 2, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 2, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
