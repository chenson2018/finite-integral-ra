/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2992
public import Solution.Theory.Distinct
public import Solution.Theory.TwoOrders

/-!
# The integral relation algebra $2992_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2992`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2992 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2992)⟩⟧ 0xfb7bd0b3fde47bdfe13dee645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2992_{3013}$ is representable: the matrix gives a representation on two independent
dense linear orders divided into dense classes, where the atom of a point and a point that is
greater in the first order is given by their classes and their comparison in the second order. -/
theorem representable_ra2992 : Representable (ComplexAlgebra ra2992) :=
  IntegralAtom.representable_of_twoOrders
    [[3, 3, 2, 3, 4, 2, 4, 4, 2, 1, 3, 3, 1, 2, 4, 4, 2, 4, 3, 2, 3, 3, 2, 1, 4, 4, 1, 2],
     [1, 2, 3, 3, 2, 3, 4, 2, 4, 4, 2, 1, 3, 3, 1, 2, 4, 4, 2, 4, 3, 2, 3, 3, 2, 1, 4, 4],
     [4, 4, 1, 2, 3, 3, 2, 3, 4, 2, 4, 4, 2, 1, 3, 3, 1, 2, 4, 4, 2, 4, 3, 2, 3, 3, 2, 1],
     [2, 1, 4, 4, 1, 2, 3, 3, 2, 3, 4, 2, 4, 4, 2, 1, 3, 3, 1, 2, 4, 4, 2, 4, 3, 2, 3, 3],
     [3, 3, 2, 1, 4, 4, 1, 2, 3, 3, 2, 3, 4, 2, 4, 4, 2, 1, 3, 3, 1, 2, 4, 4, 2, 4, 3, 2],
     [3, 2, 3, 3, 2, 1, 4, 4, 1, 2, 3, 3, 2, 3, 4, 2, 4, 4, 2, 1, 3, 3, 1, 2, 4, 4, 2, 4],
     [2, 4, 3, 2, 3, 3, 2, 1, 4, 4, 1, 2, 3, 3, 2, 3, 4, 2, 4, 4, 2, 1, 3, 3, 1, 2, 4, 4],
     [4, 4, 2, 4, 3, 2, 3, 3, 2, 1, 4, 4, 1, 2, 3, 3, 2, 3, 4, 2, 4, 4, 2, 1, 3, 3, 1, 2],
     [1, 2, 4, 4, 2, 4, 3, 2, 3, 3, 2, 1, 4, 4, 1, 2, 3, 3, 2, 3, 4, 2, 4, 4, 2, 1, 3, 3],
     [3, 3, 1, 2, 4, 4, 2, 4, 3, 2, 3, 3, 2, 1, 4, 4, 1, 2, 3, 3, 2, 3, 4, 2, 4, 4, 2, 1],
     [2, 1, 3, 3, 1, 2, 4, 4, 2, 4, 3, 2, 3, 3, 2, 1, 4, 4, 1, 2, 3, 3, 2, 3, 4, 2, 4, 4],
     [4, 4, 2, 1, 3, 3, 1, 2, 4, 4, 2, 4, 3, 2, 3, 3, 2, 1, 4, 4, 1, 2, 3, 3, 2, 3, 4, 2],
     [4, 2, 4, 4, 2, 1, 3, 3, 1, 2, 4, 4, 2, 4, 3, 2, 3, 3, 2, 1, 4, 4, 1, 2, 3, 3, 2, 3],
     [2, 3, 4, 2, 4, 4, 2, 1, 3, 3, 1, 2, 4, 4, 2, 4, 3, 2, 3, 3, 2, 1, 4, 4, 1, 2, 3, 3]]
    (by decide +kernel)

end RACatalog.S4N0
