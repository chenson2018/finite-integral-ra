/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1181
public import Solution.Theory.Distinct
public import Solution.Theory.TwoOrders

/-!
# The integral relation algebra $1181_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1181`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1181 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1181)⟩⟧ 0x16dbbd0dbade43adbf13def745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1181_{1316}$ is representable: the matrix gives a representation on two independent
dense linear orders divided into dense classes, where the atom of a point and a point that is
greater in the first order is given by their classes and their comparison in the second order. -/
theorem representable_ra1181 : Representable (ComplexAlgebra ra1181) :=
  IntegralAtom.representable_of_twoOrders
    [[3, 4, 4, 2, 1, 1, 4, 2, 2, 3, 1, 1, 2, 3, 3, 4, 1, 1],
     [1, 1, 3, 4, 4, 2, 1, 1, 4, 2, 2, 3, 1, 1, 2, 3, 3, 4],
     [3, 4, 1, 1, 3, 4, 4, 2, 1, 1, 4, 2, 2, 3, 1, 1, 2, 3],
     [2, 3, 3, 4, 1, 1, 3, 4, 4, 2, 1, 1, 4, 2, 2, 3, 1, 1],
     [1, 1, 2, 3, 3, 4, 1, 1, 3, 4, 4, 2, 1, 1, 4, 2, 2, 3],
     [2, 3, 1, 1, 2, 3, 3, 4, 1, 1, 3, 4, 4, 2, 1, 1, 4, 2],
     [4, 2, 2, 3, 1, 1, 2, 3, 3, 4, 1, 1, 3, 4, 4, 2, 1, 1],
     [1, 1, 4, 2, 2, 3, 1, 1, 2, 3, 3, 4, 1, 1, 3, 4, 4, 2],
     [4, 2, 1, 1, 4, 2, 2, 3, 1, 1, 2, 3, 3, 4, 1, 1, 3, 4]]
    (by decide +kernel)

end RACatalog.S2N1
