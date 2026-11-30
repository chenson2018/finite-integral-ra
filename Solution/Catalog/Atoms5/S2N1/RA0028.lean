/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0028
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $28_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra28`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra28 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra28)⟩⟧ 0x82c0502c10244105110421745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $28_{1316}$ is representable: the table is a representation on 18 points, which
comes from a colouring of the group `Z18`. -/
theorem representable_ra28 : Representable (ComplexAlgebra ra28) :=
  IntegralAtom.representable_of_table
    [[0, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1],
     [1, 0, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4],
     [4, 1, 0, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 2, 1, 3, 1],
     [1, 4, 1, 0, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 2, 1, 3],
     [3, 1, 4, 1, 0, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 2, 1],
     [1, 3, 1, 4, 1, 0, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 2],
     [2, 1, 3, 1, 4, 1, 0, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1],
     [1, 2, 1, 3, 1, 4, 1, 0, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4],
     [4, 1, 2, 1, 3, 1, 4, 1, 0, 1, 3, 1, 4, 1, 2, 1, 3, 1],
     [1, 4, 1, 2, 1, 3, 1, 4, 1, 0, 1, 3, 1, 4, 1, 2, 1, 3],
     [3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 0, 1, 3, 1, 4, 1, 2, 1],
     [1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 0, 1, 3, 1, 4, 1, 2],
     [2, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 0, 1, 3, 1, 4, 1],
     [1, 2, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 0, 1, 3, 1, 4],
     [4, 1, 2, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 0, 1, 3, 1],
     [1, 4, 1, 2, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 0, 1, 3],
     [3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 0, 1],
     [1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 2, 1, 3, 1, 4, 1, 0]]
    (by decide +kernel)

end RACatalog.S2N1
