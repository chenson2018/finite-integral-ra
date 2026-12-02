/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0304
public import Solution.Theory.Distinct
public import Solution.Theory.ClassOrder

/-!
# The integral relation algebra $304_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra304`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra304 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra304)⟩⟧ 0x1f85ad0824c6458dbf12c6f745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $304_{3013}$ is representable: the matrix gives a representation on a dense linear
order divided into dense classes, where the atom of a point and a greater point is the entry of the
matrix at their classes. -/
theorem representable_ra304 : Representable (ComplexAlgebra ra304) :=
  IntegralAtom.representable_of_classOrder
    [[3, 1, 1, 1, 2, 2, 2, 4, 4, 4, 4],
     [2, 3, 4, 4, 1, 1, 4, 1, 2, 4, 4],
     [2, 4, 3, 4, 1, 4, 1, 2, 4, 2, 4],
     [2, 4, 4, 3, 4, 1, 4, 1, 2, 4, 2],
     [1, 2, 2, 4, 3, 4, 4, 4, 4, 1, 2],
     [1, 2, 4, 2, 4, 3, 4, 4, 1, 2, 4],
     [1, 4, 2, 4, 4, 4, 3, 1, 4, 1, 2],
     [4, 2, 1, 2, 4, 4, 2, 3, 1, 4, 1],
     [4, 1, 4, 1, 4, 2, 4, 2, 3, 1, 4],
     [4, 4, 1, 4, 2, 1, 2, 4, 2, 3, 1],
     [4, 4, 4, 1, 1, 4, 1, 2, 4, 2, 3]]
    (by decide +kernel)

end RACatalog.S4N0
