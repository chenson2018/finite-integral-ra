/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0007
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $7_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra7`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra7 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra7)⟩⟧ 0x8090500c08241082c9042c905041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $7_{83}$ is representable: the table is a representation on 9 points, which comes
from a colouring of the group `Z9`. -/
theorem representable_ra7 : Representable (ComplexAlgebra ra7) :=
  IntegralAtom.representable_of_table
    [[0, 1, 2, 3, 1, 2, 4, 1, 2],
     [2, 0, 1, 2, 3, 1, 2, 4, 1],
     [1, 2, 0, 1, 2, 3, 1, 2, 4],
     [4, 1, 2, 0, 1, 2, 3, 1, 2],
     [2, 4, 1, 2, 0, 1, 2, 3, 1],
     [1, 2, 4, 1, 2, 0, 1, 2, 3],
     [3, 1, 2, 4, 1, 2, 0, 1, 2],
     [2, 3, 1, 2, 4, 1, 2, 0, 1],
     [1, 2, 3, 1, 2, 4, 1, 2, 0]]
    (by decide +kernel)

end RACatalog.S0N2
