/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S2N0.RA0004
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $4_{7}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra4`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra4 :
    IsoClass.HasLeastMask (s := 2) (n := 0)
      [13, 26, 17, 22]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra4)⟩⟧ 0x7923511 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $4_{7}$ is representable: the table is a representation on 9 points, which comes
from a colouring of the group `Z9`. -/
theorem representable_ra4 : Representable (ComplexAlgebra ra4) :=
  IntegralAtom.representable_of_table
    [[0, 2, 2, 1, 2, 2, 1, 2, 2],
     [2, 0, 2, 2, 1, 2, 2, 1, 2],
     [2, 2, 0, 2, 2, 1, 2, 2, 1],
     [1, 2, 2, 0, 2, 2, 1, 2, 2],
     [2, 1, 2, 2, 0, 2, 2, 1, 2],
     [2, 2, 1, 2, 2, 0, 2, 2, 1],
     [1, 2, 2, 1, 2, 2, 0, 2, 2],
     [2, 1, 2, 2, 1, 2, 2, 0, 2],
     [2, 2, 1, 2, 2, 1, 2, 2, 0]]
    (by decide +kernel)

end RACatalog.S2N0
