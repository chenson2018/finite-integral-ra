/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms2.S1N0.RA0002
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $2_{2}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2 :
    IsoClass.HasLeastMask (s := 1) (n := 0)
      [7]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2)⟩⟧ 0xe9 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2_{2}$ is representable: the table is a representation on 3 points, which comes
from a colouring of the group `Z3`. -/
theorem representable_ra2 : Representable (ComplexAlgebra ra2) :=
  IntegralAtom.representable_of_table
    [[0, 1, 1],
     [1, 0, 1],
     [1, 1, 0]]
    (by decide +kernel)

end RACatalog.S1N0
