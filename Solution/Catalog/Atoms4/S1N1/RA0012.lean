/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0012
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $12_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra12`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra12 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra12)⟩⟧ 0xcd28dc2422f28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $12_{37}$ is representable: the table is a representation on 21 points, which comes
from a colouring of the group `Z21`. -/
theorem representable_ra12 : Representable (ComplexAlgebra ra12) :=
  IntegralAtom.representable_of_table
    [[0, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1],
     [1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1],
     [1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3],
     [3, 1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1],
     [1, 3, 1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1],
     [1, 1, 3, 1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 1, 3],
     [3, 1, 1, 3, 1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 1],
     [1, 3, 1, 1, 3, 1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 1, 2, 1],
     [1, 1, 3, 1, 1, 3, 1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 1, 2],
     [2, 1, 1, 3, 1, 1, 3, 1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 1],
     [1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1],
     [1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 3],
     [3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1],
     [1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 0, 1, 1, 2, 1, 1, 2, 1],
     [1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 0, 1, 1, 2, 1, 1, 2],
     [2, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 0, 1, 1, 2, 1, 1],
     [1, 2, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 0, 1, 1, 2, 1],
     [1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 0, 1, 1, 2],
     [2, 1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 0, 1, 1],
     [1, 2, 1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 0, 1],
     [1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 0]]
    (by decide +kernel)

end RACatalog.S1N1
