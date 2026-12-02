/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0181
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $181_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra181`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra181 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra181)⟩⟧ 0x63e31039b18463033131831c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $181_{1316}$, a representation on 16 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra181Table : List (List (List ℕ)) :=
  [[[0x5014], [0xa028], [0x4051], [0x80a2], [0x145], [0x28a], [0x514], [0xa28], [0x1450],
    [0x28a0], [0x5140], [0xa280], [0x4501], [0x8a02], [0x1405], [0x280a]],
   [[0x540], [0xa80], [0x1500], [0x2a00], [0x5400], [0xa800], [0x5001], [0xa002], [0x4005],
    [0x800a], [0x15], [0x2a], [0x54], [0xa8], [0x150], [0x2a0]],
   [[0x88a], [0x1114], [0x2228], [0x4450], [0x88a0], [0x1141], [0x2282], [0x4504], [0x8a08],
    [0x1411], [0x2822], [0x5044], [0xa088], [0x4111], [0x8222], [0x445]],
   [[0xa220], [0x4441], [0x8882], [0x1105], [0x220a], [0x4414], [0x8828], [0x1051], [0x20a2],
    [0x4144], [0x8288], [0x511], [0xa22], [0x1444], [0x2888], [0x5110]]]

/-- The algebra $181_{1316}$ is representable: the table `ra181Table` is a representation on 16
points, which comes from a colouring of the group `Z16`. -/
theorem representable_ra181 : Representable (ComplexAlgebra ra181) :=
  IntegralAtom.representable_of_fastTable 0x63e31039b18463033131831c5041041 16
    ra181Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
