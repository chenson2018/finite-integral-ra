/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0003
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $3_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra3`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra3 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra3)⟩⟧ 0x4388384484128421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $3_{37}$ is representable: the table is a representation on 6 points, which comes
from a colouring of the group `Z6`. -/
theorem representable_ra3 : Representable (ComplexAlgebra ra3) :=
  IntegralAtom.representable_of_table
    [[0, 2, 3, 1, 2, 3],
     [3, 0, 2, 3, 1, 2],
     [2, 3, 0, 2, 3, 1],
     [1, 2, 3, 0, 2, 3],
     [3, 1, 2, 3, 0, 2],
     [2, 3, 1, 2, 3, 0]]
    (by decide +kernel)

end RACatalog.S1N1
