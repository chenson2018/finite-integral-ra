/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0013
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $13_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra13`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra13 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra13)⟩⟧ 0xf888836486728421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $13_{65}$ is representable: the table is a representation on 24 points, which comes
from a colouring of the group `Z24`. -/
theorem representable_ra13 : Representable (ComplexAlgebra ra13) :=
  IntegralAtom.representable_of_table
    [[0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3],
     [3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3],
     [3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1],
     [1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3],
     [3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3],
     [3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1],
     [1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3],
     [3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3],
     [3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2],
     [2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3],
     [3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3],
     [3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2],
     [2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3],
     [3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2, 3],
     [3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3, 2],
     [2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3, 3],
     [3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1, 3],
     [3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3, 1],
     [1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3, 3],
     [3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1, 3],
     [3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3, 1],
     [1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 3],
     [3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3],
     [3, 3, 1, 3, 3, 1, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 3, 0]]
    (by decide +kernel)

end RACatalog.S3N0
