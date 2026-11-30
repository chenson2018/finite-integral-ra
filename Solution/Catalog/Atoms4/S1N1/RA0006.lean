/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0006
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $6_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra6`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra6 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra6)⟩⟧ 0xcf88fc4484328421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $6_{37}$ is representable: the table is a representation on 21 points, which comes
from a colouring of the group `Z21`. -/
theorem representable_ra6 : Representable (ComplexAlgebra ra6) :=
  IntegralAtom.representable_of_table
    [[0, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3],
     [3, 0, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3],
     [3, 3, 0, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2],
     [2, 3, 3, 0, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3],
     [3, 2, 3, 3, 0, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 1, 2, 2],
     [2, 3, 2, 3, 3, 0, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 1, 2],
     [2, 2, 3, 2, 3, 3, 0, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 1],
     [1, 2, 2, 3, 2, 3, 3, 0, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3],
     [3, 1, 2, 2, 3, 2, 3, 3, 0, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3],
     [3, 3, 1, 2, 2, 3, 2, 3, 3, 0, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2],
     [2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 0, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3],
     [3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 0, 2, 2, 3, 2, 3, 3, 1, 2, 2],
     [2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 0, 2, 2, 3, 2, 3, 3, 1, 2],
     [2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 0, 2, 2, 3, 2, 3, 3, 1],
     [1, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 0, 2, 2, 3, 2, 3, 3],
     [3, 1, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 0, 2, 2, 3, 2, 3],
     [3, 3, 1, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 0, 2, 2, 3, 2],
     [2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 0, 2, 2, 3],
     [3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 0, 2, 2],
     [2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 0, 2],
     [2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 0]]
    (by decide +kernel)

end RACatalog.S1N1
