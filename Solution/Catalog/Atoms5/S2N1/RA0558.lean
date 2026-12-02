/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0558
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $558_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra558`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra558 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra558)⟩⟧ 0xa2d9902c9d4459dfe1194e0c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $558_{1316}$, a representation on 16 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra558Table : List (List (List ℕ)) :=
  [[[0x504], [0xa08], [0x501], [0xa02], [0x5040], [0xa080], [0x5010], [0xa020], [0x405],
    [0x80a], [0x105], [0x20a], [0x4050], [0x80a0], [0x1050], [0x20a0]],
   [[0x903a], [0x3065], [0x60ca], [0xc095], [0x3a9], [0x653], [0xca6], [0x95c], [0x3a90],
    [0x6530], [0xca60], [0x95c0], [0xa903], [0x5306], [0xa60c], [0x5c09]],
   [[0x8c0], [0x190], [0x230], [0x460], [0x8c00], [0x1900], [0x2300], [0x4600], [0xc008],
    [0x9001], [0x3002], [0x6004], [0x8c], [0x19], [0x23], [0x46]],
   [[0x6200], [0xc400], [0x9800], [0x3100], [0x2006], [0x400c], [0x8009], [0x1003], [0x62],
    [0xc4], [0x98], [0x31], [0x620], [0xc40], [0x980], [0x310]]]

/-- The algebra $558_{1316}$ is representable: the table `ra558Table` is a representation on 16
points, which comes from a colouring of the group `Z4xZ4`. -/
theorem representable_ra558 : Representable (ComplexAlgebra ra558) :=
  IntegralAtom.representable_of_fastTable 0xa2d9902c9d4459dfe1194e0c5041041 16
    ra558Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
