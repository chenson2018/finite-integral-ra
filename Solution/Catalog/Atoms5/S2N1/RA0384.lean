/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0384
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $384_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra384`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra384 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra384)⟩⟧ 0x16ff3d0fbbda47b9ba135e6645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $384_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra384 : ¬Representable (ComplexAlgebra ra384) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o344200040114000310410003130400023130, 0, 1, 2, 3, []⟩,
     ⟨5, 0o344200040113000310410003130400024130, 0, 1, 2, 3, []⟩,
     ⟨4, 0o411000030410000130400001130, 0, 1, 4, 2, [(0, [1, 2, 3, 0, 4])]⟩,
     ⟨4, 0o314000040110000110400003130, 0, 1, 2, 3, [(2, [0, 3, 2, 1, 4])]⟩,
     ⟨3, 0o110000010400000130, 0, 1, 4, 1, [(1, [2, 3, 0, 1]), (0, [3, 2, 1, 0])]⟩,
     ⟨2, 0o100000010, 0, 1, 1, 3, [(0, [2, 1, 0])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
