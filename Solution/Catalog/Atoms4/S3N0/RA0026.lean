/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0026
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $26_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra26`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra26 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra26)⟩⟧ 0x124823c44c328421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $26_{65}$ is representable: the table is a representation on 6 points, which comes
from a colouring of the group `Z6`. -/
theorem representable_ra26 : Representable (ComplexAlgebra ra26) :=
  IntegralAtom.representable_of_table
    [[0, 2, 1, 3, 1, 2],
     [2, 0, 2, 1, 3, 1],
     [1, 2, 0, 2, 1, 3],
     [3, 1, 2, 0, 2, 1],
     [1, 3, 1, 2, 0, 2],
     [2, 1, 3, 1, 2, 0]]
    (by decide +kernel)

end RACatalog.S3N0
