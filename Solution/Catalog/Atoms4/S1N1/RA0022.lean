/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0022
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $22_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra22`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra22 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra22)⟩⟧ 0xefc8fec4cc328421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $22_{37}$ is representable: the table is a representation on 16 points, which comes
from a colouring of the group `Z16`. -/
theorem representable_ra22 : Representable (ComplexAlgebra ra22) :=
  IntegralAtom.representable_of_table
    [[0, 2, 2, 2, 1, 2, 3, 2, 1, 3, 2, 3, 1, 3, 3, 3],
     [3, 0, 2, 2, 2, 1, 2, 3, 2, 1, 3, 2, 3, 1, 3, 3],
     [3, 3, 0, 2, 2, 2, 1, 2, 3, 2, 1, 3, 2, 3, 1, 3],
     [3, 3, 3, 0, 2, 2, 2, 1, 2, 3, 2, 1, 3, 2, 3, 1],
     [1, 3, 3, 3, 0, 2, 2, 2, 1, 2, 3, 2, 1, 3, 2, 3],
     [3, 1, 3, 3, 3, 0, 2, 2, 2, 1, 2, 3, 2, 1, 3, 2],
     [2, 3, 1, 3, 3, 3, 0, 2, 2, 2, 1, 2, 3, 2, 1, 3],
     [3, 2, 3, 1, 3, 3, 3, 0, 2, 2, 2, 1, 2, 3, 2, 1],
     [1, 3, 2, 3, 1, 3, 3, 3, 0, 2, 2, 2, 1, 2, 3, 2],
     [2, 1, 3, 2, 3, 1, 3, 3, 3, 0, 2, 2, 2, 1, 2, 3],
     [3, 2, 1, 3, 2, 3, 1, 3, 3, 3, 0, 2, 2, 2, 1, 2],
     [2, 3, 2, 1, 3, 2, 3, 1, 3, 3, 3, 0, 2, 2, 2, 1],
     [1, 2, 3, 2, 1, 3, 2, 3, 1, 3, 3, 3, 0, 2, 2, 2],
     [2, 1, 2, 3, 2, 1, 3, 2, 3, 1, 3, 3, 3, 0, 2, 2],
     [2, 2, 1, 2, 3, 2, 1, 3, 2, 3, 1, 3, 3, 3, 0, 2],
     [2, 2, 2, 1, 2, 3, 2, 1, 3, 2, 3, 1, 3, 3, 3, 0]]
    (by decide +kernel)

end RACatalog.S1N1
