/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0123
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $123_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra123`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra123 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra123)⟩⟧ 0x209110088904109f211102045041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $123_{1316}$ is representable: the table is a representation on 12 points, which
comes from a colouring of the group `Z12`. -/
theorem representable_ra123 : Representable (ComplexAlgebra ra123) :=
  IntegralAtom.representable_of_table
    [[0, 2, 2, 3, 2, 2, 1, 2, 2, 4, 2, 2],
     [2, 0, 2, 2, 3, 2, 2, 1, 2, 2, 4, 2],
     [2, 2, 0, 2, 2, 3, 2, 2, 1, 2, 2, 4],
     [4, 2, 2, 0, 2, 2, 3, 2, 2, 1, 2, 2],
     [2, 4, 2, 2, 0, 2, 2, 3, 2, 2, 1, 2],
     [2, 2, 4, 2, 2, 0, 2, 2, 3, 2, 2, 1],
     [1, 2, 2, 4, 2, 2, 0, 2, 2, 3, 2, 2],
     [2, 1, 2, 2, 4, 2, 2, 0, 2, 2, 3, 2],
     [2, 2, 1, 2, 2, 4, 2, 2, 0, 2, 2, 3],
     [3, 2, 2, 1, 2, 2, 4, 2, 2, 0, 2, 2],
     [2, 3, 2, 2, 1, 2, 2, 4, 2, 2, 0, 2],
     [2, 2, 3, 2, 2, 1, 2, 2, 4, 2, 2, 0]]
    (by decide +kernel)

end RACatalog.S2N1
