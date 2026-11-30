/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0182
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $182_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra182`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra182 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra182)⟩⟧ 0x63e31039b18463073131831c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $182_{1316}$ is representable: the table is a representation on 24 points, which
comes from a colouring of the group `Z24`. -/
theorem representable_ra182 : Representable (ComplexAlgebra ra182) :=
  IntegralAtom.representable_of_table
    [[0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4],
     [4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1],
     [1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4],
     [4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1],
     [1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4],
     [4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2],
     [2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4],
     [4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2],
     [2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4],
     [4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1],
     [1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3],
     [3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2],
     [2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4],
     [4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 1],
     [1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3],
     [3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3, 2],
     [2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2, 3],
     [3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3, 2],
     [2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1, 3],
     [3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3, 1],
     [1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1, 3],
     [3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3, 1],
     [1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0, 3],
     [3, 1, 3, 1, 3, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 2, 4, 2, 4, 1, 4, 1, 4, 0]]
    (by decide +kernel)

end RACatalog.S2N1
