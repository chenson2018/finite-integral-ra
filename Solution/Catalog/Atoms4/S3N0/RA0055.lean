/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0055
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $55_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra55`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra55 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra55)⟩⟧ 0x7ae8a3e4eef28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $55_{65}$ is representable: the table is a representation on 20 points, which comes
from a colouring of the group `Z5:Z4`. -/
theorem representable_ra55 : Representable (ComplexAlgebra ra55) :=
  IntegralAtom.representable_of_table
    [[0, 1, 2, 1, 1, 1, 1, 3, 3, 2, 3, 1, 3, 3, 3, 1, 1, 1, 2, 2],
     [1, 0, 1, 2, 1, 3, 3, 3, 3, 1, 1, 1, 2, 1, 1, 2, 1, 3, 2, 3],
     [2, 1, 0, 1, 2, 2, 1, 1, 3, 1, 3, 3, 3, 1, 3, 2, 1, 3, 1, 1],
     [1, 2, 1, 0, 2, 3, 1, 3, 1, 2, 2, 1, 1, 1, 3, 1, 3, 3, 1, 3],
     [1, 1, 2, 2, 0, 1, 2, 1, 1, 1, 1, 3, 3, 2, 3, 1, 3, 3, 3, 1],
     [1, 3, 2, 3, 1, 0, 1, 2, 1, 3, 3, 3, 3, 1, 1, 1, 2, 1, 1, 2],
     [1, 3, 1, 1, 2, 1, 0, 1, 2, 2, 1, 1, 3, 1, 3, 3, 3, 1, 3, 2],
     [3, 3, 1, 3, 1, 2, 1, 0, 2, 3, 1, 3, 1, 2, 2, 1, 1, 1, 3, 1],
     [3, 3, 3, 1, 1, 1, 2, 2, 0, 1, 2, 1, 1, 1, 1, 3, 3, 2, 3, 1],
     [2, 1, 1, 2, 1, 3, 2, 3, 1, 0, 1, 2, 1, 3, 3, 3, 3, 1, 1, 1],
     [3, 1, 3, 2, 1, 3, 1, 1, 2, 1, 0, 1, 2, 2, 1, 1, 3, 1, 3, 3],
     [1, 1, 3, 1, 3, 3, 1, 3, 1, 2, 1, 0, 2, 3, 1, 3, 1, 2, 2, 1],
     [3, 2, 3, 1, 3, 3, 3, 1, 1, 1, 2, 2, 0, 1, 2, 1, 1, 1, 1, 3],
     [3, 1, 1, 1, 2, 1, 1, 2, 1, 3, 2, 3, 1, 0, 1, 2, 1, 3, 3, 3],
     [3, 1, 3, 3, 3, 1, 3, 2, 1, 3, 1, 1, 2, 1, 0, 1, 2, 2, 1, 1],
     [1, 2, 2, 1, 1, 1, 3, 1, 3, 3, 1, 3, 1, 2, 1, 0, 2, 3, 1, 3],
     [1, 1, 1, 3, 3, 2, 3, 1, 3, 3, 3, 1, 1, 1, 2, 2, 0, 1, 2, 1],
     [1, 3, 3, 3, 3, 1, 1, 1, 2, 1, 1, 2, 1, 3, 2, 3, 1, 0, 1, 2],
     [2, 2, 1, 1, 3, 1, 3, 3, 3, 1, 3, 2, 1, 3, 1, 1, 2, 1, 0, 1],
     [2, 3, 1, 3, 1, 2, 2, 1, 1, 1, 3, 1, 3, 3, 1, 3, 1, 2, 1, 0]]
    (by decide +kernel)

end RACatalog.S3N0
