/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0049
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $49_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra49`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra49 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra49)⟩⟧ 0x8090500c0824109b2104226c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $49_{1316}$ is representable: the table is a representation on 18 points, which
comes from a colouring of the group `Z18`. -/
theorem representable_ra49 : Representable (ComplexAlgebra ra49) :=
  IntegralAtom.representable_of_table
    [[0, 2, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 4, 2, 1, 2, 1, 2],
     [2, 0, 2, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 4, 2, 1, 2, 1],
     [1, 2, 0, 2, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 4, 2, 1, 2],
     [2, 1, 2, 0, 2, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 4, 2, 1],
     [1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 4, 2],
     [2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 4],
     [4, 2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2],
     [2, 4, 2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 3, 2, 1, 2, 1],
     [1, 2, 4, 2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 3, 2, 1, 2],
     [2, 1, 2, 4, 2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 3, 2, 1],
     [1, 2, 1, 2, 4, 2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 3, 2],
     [2, 1, 2, 1, 2, 4, 2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 3],
     [3, 2, 1, 2, 1, 2, 4, 2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2],
     [2, 3, 2, 1, 2, 1, 2, 4, 2, 1, 2, 1, 2, 0, 2, 1, 2, 1],
     [1, 2, 3, 2, 1, 2, 1, 2, 4, 2, 1, 2, 1, 2, 0, 2, 1, 2],
     [2, 1, 2, 3, 2, 1, 2, 1, 2, 4, 2, 1, 2, 1, 2, 0, 2, 1],
     [1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 4, 2, 1, 2, 1, 2, 0, 2],
     [2, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 4, 2, 1, 2, 1, 2, 0]]
    (by decide +kernel)

end RACatalog.S2N1
