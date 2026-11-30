/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0061
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $61_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra61`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra61 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra61)⟩⟧ 0xc3db503cb8e45b8ac934ecd05041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $61_{83}$ is representable: the table is a representation on 13 points, which comes
from a colouring of the group `Z13`. -/
theorem representable_ra61 : Representable (ComplexAlgebra ra61) :=
  IntegralAtom.representable_of_table
    [[0, 1, 4, 1, 2, 4, 4, 3, 3, 1, 2, 3, 2],
     [2, 0, 1, 4, 1, 2, 4, 4, 3, 3, 1, 2, 3],
     [3, 2, 0, 1, 4, 1, 2, 4, 4, 3, 3, 1, 2],
     [2, 3, 2, 0, 1, 4, 1, 2, 4, 4, 3, 3, 1],
     [1, 2, 3, 2, 0, 1, 4, 1, 2, 4, 4, 3, 3],
     [3, 1, 2, 3, 2, 0, 1, 4, 1, 2, 4, 4, 3],
     [3, 3, 1, 2, 3, 2, 0, 1, 4, 1, 2, 4, 4],
     [4, 3, 3, 1, 2, 3, 2, 0, 1, 4, 1, 2, 4],
     [4, 4, 3, 3, 1, 2, 3, 2, 0, 1, 4, 1, 2],
     [2, 4, 4, 3, 3, 1, 2, 3, 2, 0, 1, 4, 1],
     [1, 2, 4, 4, 3, 3, 1, 2, 3, 2, 0, 1, 4],
     [4, 1, 2, 4, 4, 3, 3, 1, 2, 3, 2, 0, 1],
     [1, 4, 1, 2, 4, 4, 3, 3, 1, 2, 3, 2, 0]]
    (by decide +kernel)

end RACatalog.S0N2
