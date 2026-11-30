/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0787
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $787_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra787`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra787 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra787)⟩⟧ 0x16dab90dba5c42a45c139cc0c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $787_{1316}$ is representable: the table is a representation on 15 points, which
comes from a colouring of the group `Z15`. -/
theorem representable_ra787 : Representable (ComplexAlgebra ra787) :=
  IntegralAtom.representable_of_table
    [[0, 3, 3, 1, 3, 2, 1, 4, 3, 1, 2, 4, 1, 4, 4],
     [4, 0, 3, 3, 1, 3, 2, 1, 4, 3, 1, 2, 4, 1, 4],
     [4, 4, 0, 3, 3, 1, 3, 2, 1, 4, 3, 1, 2, 4, 1],
     [1, 4, 4, 0, 3, 3, 1, 3, 2, 1, 4, 3, 1, 2, 4],
     [4, 1, 4, 4, 0, 3, 3, 1, 3, 2, 1, 4, 3, 1, 2],
     [2, 4, 1, 4, 4, 0, 3, 3, 1, 3, 2, 1, 4, 3, 1],
     [1, 2, 4, 1, 4, 4, 0, 3, 3, 1, 3, 2, 1, 4, 3],
     [3, 1, 2, 4, 1, 4, 4, 0, 3, 3, 1, 3, 2, 1, 4],
     [4, 3, 1, 2, 4, 1, 4, 4, 0, 3, 3, 1, 3, 2, 1],
     [1, 4, 3, 1, 2, 4, 1, 4, 4, 0, 3, 3, 1, 3, 2],
     [2, 1, 4, 3, 1, 2, 4, 1, 4, 4, 0, 3, 3, 1, 3],
     [3, 2, 1, 4, 3, 1, 2, 4, 1, 4, 4, 0, 3, 3, 1],
     [1, 3, 2, 1, 4, 3, 1, 2, 4, 1, 4, 4, 0, 3, 3],
     [3, 1, 3, 2, 1, 4, 3, 1, 2, 4, 1, 4, 4, 0, 3],
     [3, 3, 1, 3, 2, 1, 4, 3, 1, 2, 4, 1, 4, 4, 0]]
    (by decide +kernel)

end RACatalog.S2N1
