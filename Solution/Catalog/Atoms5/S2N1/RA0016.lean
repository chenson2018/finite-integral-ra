/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0016
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $16_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra16`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra16 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra16)⟩⟧ 0x83c2103c10844103312083145041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $16_{1316}$ is representable: the table is a representation on 15 points, which
comes from a colouring of the group `Z15`. -/
theorem representable_ra16 : Representable (ComplexAlgebra ra16) :=
  IntegralAtom.representable_of_table
    [[0, 3, 4, 1, 3, 4, 2, 3, 4, 2, 3, 4, 1, 3, 4],
     [4, 0, 3, 4, 1, 3, 4, 2, 3, 4, 2, 3, 4, 1, 3],
     [3, 4, 0, 3, 4, 1, 3, 4, 2, 3, 4, 2, 3, 4, 1],
     [1, 3, 4, 0, 3, 4, 1, 3, 4, 2, 3, 4, 2, 3, 4],
     [4, 1, 3, 4, 0, 3, 4, 1, 3, 4, 2, 3, 4, 2, 3],
     [3, 4, 1, 3, 4, 0, 3, 4, 1, 3, 4, 2, 3, 4, 2],
     [2, 3, 4, 1, 3, 4, 0, 3, 4, 1, 3, 4, 2, 3, 4],
     [4, 2, 3, 4, 1, 3, 4, 0, 3, 4, 1, 3, 4, 2, 3],
     [3, 4, 2, 3, 4, 1, 3, 4, 0, 3, 4, 1, 3, 4, 2],
     [2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 3, 4, 1, 3, 4],
     [4, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 3, 4, 1, 3],
     [3, 4, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 3, 4, 1],
     [1, 3, 4, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 3, 4],
     [4, 1, 3, 4, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 3],
     [3, 4, 1, 3, 4, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0]]
    (by decide +kernel)

end RACatalog.S2N1
