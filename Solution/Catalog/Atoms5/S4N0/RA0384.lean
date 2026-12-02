/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0384
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $384_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra384`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra384 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra384)⟩⟧ 0x9c18d0c64c6418d9c10c6c645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $384_{3013}$, a representation on 16 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra384Table : List (List (List ℕ)) :=
  [[[0x88a], [0x4441], [0x2228], [0x1105], [0x88a0], [0x4414], [0x2282], [0x1051], [0x8a08],
    [0x4144], [0x2822], [0x511], [0xa088], [0x1444], [0x8222], [0x5110]],
   [[0xa220], [0x1114], [0x8882], [0x4450], [0x220a], [0x1141], [0x8828], [0x4504], [0x20a2],
    [0x1411], [0x8288], [0x5044], [0xa22], [0x4111], [0x2888], [0x445]],
   [[0x5014], [0xa028], [0x4051], [0x80a2], [0x145], [0x28a], [0x514], [0xa28], [0x1450],
    [0x28a0], [0x5140], [0xa280], [0x4501], [0x8a02], [0x1405], [0x280a]],
   [[0x540], [0xa80], [0x1500], [0x2a00], [0x5400], [0xa800], [0x5001], [0xa002], [0x4005],
    [0x800a], [0x15], [0x2a], [0x54], [0xa8], [0x150], [0x2a0]]]

/-- The algebra $384_{3013}$ is representable: the table `ra384Table` is a representation on 16
points, which comes from a colouring of the group `D16`. -/
theorem representable_ra384 : Representable (ComplexAlgebra ra384) :=
  IntegralAtom.representable_of_fastTable 0x9c18d0c64c6418d9c10c6c645041041 16
    ra384Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
