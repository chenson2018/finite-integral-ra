/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S0N1.RA0003
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $3_{3}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra3`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra3 :
    IsoClass.HasLeastMask (s := 0) (n := 1)
      [13, 14]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra3)⟩⟧ 0x6f3e511 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $3_{3}$ is representable: the table is a representation on 7 points, which comes
from a colouring of the group `Z7`. -/
theorem representable_ra3 : Representable (ComplexAlgebra ra3) :=
  IntegralAtom.representable_of_table
    [[0, 1, 1, 2, 1, 2, 2],
     [2, 0, 1, 1, 2, 1, 2],
     [2, 2, 0, 1, 1, 2, 1],
     [1, 2, 2, 0, 1, 1, 2],
     [2, 1, 2, 2, 0, 1, 1],
     [1, 2, 1, 2, 2, 0, 1],
     [1, 1, 2, 1, 2, 2, 0]]
    (by decide +kernel)

end RACatalog.S0N1
