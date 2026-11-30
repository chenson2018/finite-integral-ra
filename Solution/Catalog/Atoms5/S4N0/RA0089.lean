/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0089
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $89_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra89`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra89 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra89)⟩⟧ 0xf8421080c4c440436120c60c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $89_{3013}$ is representable: the table is a representation on 24 points, which
comes from a colouring of the group `D24`. -/
theorem representable_ra89 : Representable (ComplexAlgebra ra89) :=
  IntegralAtom.representable_of_table
    [[0, 2, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 3, 4, 4],
     [2, 0, 4, 4, 3, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4],
     [4, 4, 0, 2, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 3],
     [4, 4, 2, 0, 4, 4, 3, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 3, 1, 4, 4, 2, 1],
     [1, 3, 4, 4, 0, 2, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4],
     [2, 1, 4, 4, 2, 0, 4, 4, 3, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 3, 1, 4, 4],
     [4, 4, 1, 3, 4, 4, 0, 2, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 2, 4, 4, 1, 3],
     [4, 4, 2, 1, 4, 4, 2, 0, 4, 4, 3, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 3, 1],
     [1, 3, 4, 4, 1, 3, 4, 4, 0, 2, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 2, 4, 4],
     [3, 1, 4, 4, 2, 1, 4, 4, 2, 0, 4, 4, 3, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4],
     [4, 4, 1, 3, 4, 4, 1, 3, 4, 4, 0, 2, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 2],
     [4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 2, 0, 4, 4, 3, 1, 4, 4, 3, 1, 4, 4, 2, 1],
     [1, 2, 4, 4, 1, 3, 4, 4, 1, 3, 4, 4, 0, 2, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4],
     [2, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 2, 0, 4, 4, 3, 1, 4, 4, 3, 1, 4, 4],
     [4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 3, 4, 4, 0, 2, 4, 4, 1, 2, 4, 4, 1, 3],
     [4, 4, 2, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 2, 0, 4, 4, 3, 1, 4, 4, 3, 1],
     [1, 3, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 3, 4, 4, 0, 2, 4, 4, 1, 2, 4, 4],
     [3, 1, 4, 4, 2, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 2, 0, 4, 4, 3, 1, 4, 4],
     [4, 4, 1, 3, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 3, 4, 4, 0, 2, 4, 4, 1, 2],
     [4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 2, 0, 4, 4, 3, 1],
     [1, 2, 4, 4, 1, 3, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 3, 4, 4, 0, 2, 4, 4],
     [3, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 2, 0, 4, 4],
     [4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 2, 4, 4, 1, 3, 4, 4, 1, 3, 4, 4, 0, 2],
     [4, 4, 3, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 3, 1, 4, 4, 2, 1, 4, 4, 2, 0]]
    (by decide +kernel)

end RACatalog.S4N0
