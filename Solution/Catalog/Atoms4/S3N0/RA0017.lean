/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0017
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $17_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra17`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra17 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra17)⟩⟧ 0x78a88524a2d28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $17_{65}$ is representable: the table is a representation on 15 points, which comes
from a colouring of the group `Z15`. -/
theorem representable_ra17 : Representable (ComplexAlgebra ra17) :=
  IntegralAtom.representable_of_table
    [[0, 1, 3, 3, 1, 2, 1, 3, 3, 1, 2, 1, 3, 3, 1],
     [1, 0, 1, 3, 3, 1, 2, 1, 3, 3, 1, 2, 1, 3, 3],
     [3, 1, 0, 1, 3, 3, 1, 2, 1, 3, 3, 1, 2, 1, 3],
     [3, 3, 1, 0, 1, 3, 3, 1, 2, 1, 3, 3, 1, 2, 1],
     [1, 3, 3, 1, 0, 1, 3, 3, 1, 2, 1, 3, 3, 1, 2],
     [2, 1, 3, 3, 1, 0, 1, 3, 3, 1, 2, 1, 3, 3, 1],
     [1, 2, 1, 3, 3, 1, 0, 1, 3, 3, 1, 2, 1, 3, 3],
     [3, 1, 2, 1, 3, 3, 1, 0, 1, 3, 3, 1, 2, 1, 3],
     [3, 3, 1, 2, 1, 3, 3, 1, 0, 1, 3, 3, 1, 2, 1],
     [1, 3, 3, 1, 2, 1, 3, 3, 1, 0, 1, 3, 3, 1, 2],
     [2, 1, 3, 3, 1, 2, 1, 3, 3, 1, 0, 1, 3, 3, 1],
     [1, 2, 1, 3, 3, 1, 2, 1, 3, 3, 1, 0, 1, 3, 3],
     [3, 1, 2, 1, 3, 3, 1, 2, 1, 3, 3, 1, 0, 1, 3],
     [3, 3, 1, 2, 1, 3, 3, 1, 2, 1, 3, 3, 1, 0, 1],
     [1, 3, 3, 1, 2, 1, 3, 3, 1, 2, 1, 3, 3, 1, 0]]
    (by decide +kernel)

end RACatalog.S3N0
