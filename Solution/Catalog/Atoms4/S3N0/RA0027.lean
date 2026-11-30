/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0027
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $27_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra27`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra27 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra27)⟩⟧ 0x124827e44e728421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $27_{65}$ is representable: the table is a representation on 10 points, which comes
from a colouring of the group `Z10`. -/
theorem representable_ra27 : Representable (ComplexAlgebra ra27) :=
  IntegralAtom.representable_of_table
    [[0, 1, 1, 2, 2, 3, 2, 2, 1, 1],
     [1, 0, 1, 1, 2, 2, 3, 2, 2, 1],
     [1, 1, 0, 1, 1, 2, 2, 3, 2, 2],
     [2, 1, 1, 0, 1, 1, 2, 2, 3, 2],
     [2, 2, 1, 1, 0, 1, 1, 2, 2, 3],
     [3, 2, 2, 1, 1, 0, 1, 1, 2, 2],
     [2, 3, 2, 2, 1, 1, 0, 1, 1, 2],
     [2, 2, 3, 2, 2, 1, 1, 0, 1, 1],
     [1, 2, 2, 3, 2, 2, 1, 1, 0, 1],
     [1, 1, 2, 2, 3, 2, 2, 1, 1, 0]]
    (by decide +kernel)

end RACatalog.S3N0
