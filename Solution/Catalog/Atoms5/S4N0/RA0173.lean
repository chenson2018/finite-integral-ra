/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0173
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $173_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra173`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra173 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra173)⟩⟧ 0x14105046446410555104657c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $173_{3013}$ is representable: the table is a representation on 18 points, which
comes from a colouring of the group `Z6xZ3`. -/
theorem representable_ra173 : Representable (ComplexAlgebra ra173) :=
  IntegralAtom.representable_of_table
    [[0, 1, 1, 1, 2, 3, 1, 3, 2, 4, 1, 1, 1, 2, 3, 1, 3, 2],
     [1, 0, 1, 3, 1, 2, 2, 1, 3, 1, 4, 1, 3, 1, 2, 2, 1, 3],
     [1, 1, 0, 2, 3, 1, 3, 2, 1, 1, 1, 4, 2, 3, 1, 3, 2, 1],
     [1, 3, 2, 0, 1, 1, 1, 2, 3, 1, 3, 2, 4, 1, 1, 1, 2, 3],
     [2, 1, 3, 1, 0, 1, 3, 1, 2, 2, 1, 3, 1, 4, 1, 3, 1, 2],
     [3, 2, 1, 1, 1, 0, 2, 3, 1, 3, 2, 1, 1, 1, 4, 2, 3, 1],
     [1, 2, 3, 1, 3, 2, 0, 1, 1, 1, 2, 3, 1, 3, 2, 4, 1, 1],
     [3, 1, 2, 2, 1, 3, 1, 0, 1, 3, 1, 2, 2, 1, 3, 1, 4, 1],
     [2, 3, 1, 3, 2, 1, 1, 1, 0, 2, 3, 1, 3, 2, 1, 1, 1, 4],
     [4, 1, 1, 1, 2, 3, 1, 3, 2, 0, 1, 1, 1, 2, 3, 1, 3, 2],
     [1, 4, 1, 3, 1, 2, 2, 1, 3, 1, 0, 1, 3, 1, 2, 2, 1, 3],
     [1, 1, 4, 2, 3, 1, 3, 2, 1, 1, 1, 0, 2, 3, 1, 3, 2, 1],
     [1, 3, 2, 4, 1, 1, 1, 2, 3, 1, 3, 2, 0, 1, 1, 1, 2, 3],
     [2, 1, 3, 1, 4, 1, 3, 1, 2, 2, 1, 3, 1, 0, 1, 3, 1, 2],
     [3, 2, 1, 1, 1, 4, 2, 3, 1, 3, 2, 1, 1, 1, 0, 2, 3, 1],
     [1, 2, 3, 1, 3, 2, 4, 1, 1, 1, 2, 3, 1, 3, 2, 0, 1, 1],
     [3, 1, 2, 2, 1, 3, 1, 4, 1, 3, 1, 2, 2, 1, 3, 1, 0, 1],
     [2, 3, 1, 3, 2, 1, 1, 1, 4, 2, 3, 1, 3, 2, 1, 1, 1, 0]]
    (by decide +kernel)

end RACatalog.S4N0
