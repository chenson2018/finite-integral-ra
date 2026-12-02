/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1236
public import Solution.Theory.Distinct
public import Solution.Theory.TwoOrders

/-!
# The integral relation algebra $1236_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1236`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1236 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1236)⟩⟧ 0x1edf9d0efade43bdbf13d6f745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1236_{1316}$ is representable: the matrix gives a representation on two independent
dense linear orders divided into dense classes, where the atom of a point and a point that is
greater in the first order is given by their classes and their comparison in the second order. -/
theorem representable_ra1236 : Representable (ComplexAlgebra ra1236) :=
  IntegralAtom.representable_of_twoOrders
    [[3, 3, 2, 4, 4, 2, 1, 1],
     [1, 4, 4, 3, 2, 1, 3, 2],
     [4, 1, 1, 2, 3, 4, 2, 3],
     [2, 2, 3, 1, 1, 3, 4, 4]]
    (by decide +kernel)

end RACatalog.S2N1
