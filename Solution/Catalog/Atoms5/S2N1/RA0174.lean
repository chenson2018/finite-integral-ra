/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0174
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $174_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra174`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra174 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra174)⟩⟧ 0x63e31039b18463032131820c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $174_{1316}$ is representable: the table is a representation on 16 points, which
comes from a colouring of the group `Z8xZ2`. -/
theorem representable_ra174 : Representable (ComplexAlgebra ra174) :=
  IntegralAtom.representable_of_table
    [[0, 2, 3, 3, 1, 2, 3, 4, 1, 2, 4, 3, 1, 2, 4, 4],
     [2, 0, 3, 3, 2, 1, 4, 3, 2, 1, 3, 4, 2, 1, 4, 4],
     [4, 4, 0, 2, 3, 3, 1, 2, 3, 4, 1, 2, 4, 3, 1, 2],
     [4, 4, 2, 0, 3, 3, 2, 1, 4, 3, 2, 1, 3, 4, 2, 1],
     [1, 2, 4, 4, 0, 2, 3, 3, 1, 2, 3, 4, 1, 2, 4, 3],
     [2, 1, 4, 4, 2, 0, 3, 3, 2, 1, 4, 3, 2, 1, 3, 4],
     [4, 3, 1, 2, 4, 4, 0, 2, 3, 3, 1, 2, 3, 4, 1, 2],
     [3, 4, 2, 1, 4, 4, 2, 0, 3, 3, 2, 1, 4, 3, 2, 1],
     [1, 2, 4, 3, 1, 2, 4, 4, 0, 2, 3, 3, 1, 2, 3, 4],
     [2, 1, 3, 4, 2, 1, 4, 4, 2, 0, 3, 3, 2, 1, 4, 3],
     [3, 4, 1, 2, 4, 3, 1, 2, 4, 4, 0, 2, 3, 3, 1, 2],
     [4, 3, 2, 1, 3, 4, 2, 1, 4, 4, 2, 0, 3, 3, 2, 1],
     [1, 2, 3, 4, 1, 2, 4, 3, 1, 2, 4, 4, 0, 2, 3, 3],
     [2, 1, 4, 3, 2, 1, 3, 4, 2, 1, 4, 4, 2, 0, 3, 3],
     [3, 3, 1, 2, 3, 4, 1, 2, 4, 3, 1, 2, 4, 4, 0, 2],
     [3, 3, 2, 1, 4, 3, 2, 1, 3, 4, 2, 1, 4, 4, 2, 0]]
    (by decide +kernel)

end RACatalog.S2N1
