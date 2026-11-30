/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S2N0.RA0007
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $7_{7}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra7`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra7 :
    IsoClass.HasLeastMask (s := 2) (n := 0)
      [13, 26, 17, 22]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra7)⟩⟧ 0x7d37511 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $7_{7}$ is representable: the table is a representation on 9 points, which comes
from a colouring of the group `Z3xZ3`. -/
theorem representable_ra7 : Representable (ComplexAlgebra ra7) :=
  IntegralAtom.representable_of_table
    [[0, 1, 1, 1, 2, 2, 1, 2, 2],
     [1, 0, 1, 2, 1, 2, 2, 1, 2],
     [1, 1, 0, 2, 2, 1, 2, 2, 1],
     [1, 2, 2, 0, 1, 1, 1, 2, 2],
     [2, 1, 2, 1, 0, 1, 2, 1, 2],
     [2, 2, 1, 1, 1, 0, 2, 2, 1],
     [1, 2, 2, 1, 2, 2, 0, 1, 1],
     [2, 1, 2, 2, 1, 2, 1, 0, 1],
     [2, 2, 1, 2, 2, 1, 1, 1, 0]]
    (by decide +kernel)

end RACatalog.S2N0
