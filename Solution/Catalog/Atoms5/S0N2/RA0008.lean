/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0008
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $8_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra8`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra8 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra8)⟩⟧ 0x8090500c08241086f9042f985041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $8_{83}$ is representable: the table is a representation on 21 points, which comes
from a colouring of the group `Z21`. -/
theorem representable_ra8 : Representable (ComplexAlgebra ra8) :=
  IntegralAtom.representable_of_table
    [[0, 1, 1, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 2, 4, 1, 1, 2, 1, 2, 2],
     [2, 0, 1, 1, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 2, 4, 1, 1, 2, 1, 2],
     [2, 2, 0, 1, 1, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 2, 4, 1, 1, 2, 1],
     [1, 2, 2, 0, 1, 1, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 2, 4, 1, 1, 2],
     [2, 1, 2, 2, 0, 1, 1, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 2, 4, 1, 1],
     [1, 2, 1, 2, 2, 0, 1, 1, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 2, 4, 1],
     [1, 1, 2, 1, 2, 2, 0, 1, 1, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 2, 4],
     [4, 1, 1, 2, 1, 2, 2, 0, 1, 1, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 2],
     [2, 4, 1, 1, 2, 1, 2, 2, 0, 1, 1, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2],
     [2, 2, 4, 1, 1, 2, 1, 2, 2, 0, 1, 1, 2, 1, 2, 2, 3, 1, 1, 2, 1],
     [1, 2, 2, 4, 1, 1, 2, 1, 2, 2, 0, 1, 1, 2, 1, 2, 2, 3, 1, 1, 2],
     [2, 1, 2, 2, 4, 1, 1, 2, 1, 2, 2, 0, 1, 1, 2, 1, 2, 2, 3, 1, 1],
     [1, 2, 1, 2, 2, 4, 1, 1, 2, 1, 2, 2, 0, 1, 1, 2, 1, 2, 2, 3, 1],
     [1, 1, 2, 1, 2, 2, 4, 1, 1, 2, 1, 2, 2, 0, 1, 1, 2, 1, 2, 2, 3],
     [3, 1, 1, 2, 1, 2, 2, 4, 1, 1, 2, 1, 2, 2, 0, 1, 1, 2, 1, 2, 2],
     [2, 3, 1, 1, 2, 1, 2, 2, 4, 1, 1, 2, 1, 2, 2, 0, 1, 1, 2, 1, 2],
     [2, 2, 3, 1, 1, 2, 1, 2, 2, 4, 1, 1, 2, 1, 2, 2, 0, 1, 1, 2, 1],
     [1, 2, 2, 3, 1, 1, 2, 1, 2, 2, 4, 1, 1, 2, 1, 2, 2, 0, 1, 1, 2],
     [2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 2, 4, 1, 1, 2, 1, 2, 2, 0, 1, 1],
     [1, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 2, 4, 1, 1, 2, 1, 2, 2, 0, 1],
     [1, 1, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 2, 4, 1, 1, 2, 1, 2, 2, 0]]
    (by decide +kernel)

end RACatalog.S0N2
