/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0084
public import Solution.Theory.Distinct
public import Solution.Theory.FiniteRep

/-!
# The integral relation algebra $84_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra84`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra84 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra84)⟩⟧ 0x1aec110ee91044101111101145041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $84_{1316}$ is representable: the table is a representation on 16 points, which
comes from a colouring of the group `Z4:Z4`. -/
theorem representable_ra84 : Representable (ComplexAlgebra ra84) :=
  IntegralAtom.representable_of_table
    [[0, 3, 1, 4, 3, 3, 4, 4, 1, 4, 2, 3, 4, 4, 3, 3],
     [4, 0, 3, 1, 3, 4, 4, 3, 3, 1, 4, 2, 4, 3, 3, 4],
     [1, 4, 0, 3, 4, 4, 3, 3, 2, 3, 1, 4, 3, 3, 4, 4],
     [3, 1, 4, 0, 4, 3, 3, 4, 4, 2, 3, 1, 3, 4, 4, 3],
     [4, 4, 3, 3, 0, 3, 1, 4, 3, 3, 4, 4, 1, 4, 2, 3],
     [4, 3, 3, 4, 4, 0, 3, 1, 3, 4, 4, 3, 3, 1, 4, 2],
     [3, 3, 4, 4, 1, 4, 0, 3, 4, 4, 3, 3, 2, 3, 1, 4],
     [3, 4, 4, 3, 3, 1, 4, 0, 4, 3, 3, 4, 4, 2, 3, 1],
     [1, 4, 2, 3, 4, 4, 3, 3, 0, 3, 1, 4, 3, 3, 4, 4],
     [3, 1, 4, 2, 4, 3, 3, 4, 4, 0, 3, 1, 3, 4, 4, 3],
     [2, 3, 1, 4, 3, 3, 4, 4, 1, 4, 0, 3, 4, 4, 3, 3],
     [4, 2, 3, 1, 3, 4, 4, 3, 3, 1, 4, 0, 4, 3, 3, 4],
     [3, 3, 4, 4, 1, 4, 2, 3, 4, 4, 3, 3, 0, 3, 1, 4],
     [3, 4, 4, 3, 3, 1, 4, 2, 4, 3, 3, 4, 4, 0, 3, 1],
     [4, 4, 3, 3, 2, 3, 1, 4, 3, 3, 4, 4, 1, 4, 0, 3],
     [4, 3, 3, 4, 4, 2, 3, 1, 3, 4, 4, 3, 3, 1, 4, 0]]
    (by decide +kernel)

end RACatalog.S2N1
