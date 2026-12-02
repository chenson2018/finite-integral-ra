/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0170
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $170_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra170`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra170 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra170)⟩⟧ 0x61a31019a1842201113181145041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $170_{1316}$, a representation on 8 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra170Table : List (List (List ℕ)) :=
  [[[0x44], [0x88], [0x11], [0x22], [0x44], [0x88], [0x11], [0x22]],
   [[0x10], [0x20], [0x40], [0x80], [0x1], [0x2], [0x4], [0x8]],
   [[0xa], [0x14], [0x28], [0x50], [0xa0], [0x41], [0x82], [0x5]],
   [[0xa0], [0x41], [0x82], [0x5], [0xa], [0x14], [0x28], [0x50]]]

/-- The algebra $170_{1316}$ is representable: the table `ra170Table` is a representation on 8
points, which comes from a colouring of the group `Z8`. -/
theorem representable_ra170 : Representable (ComplexAlgebra ra170) :=
  IntegralAtom.representable_of_fastTable 0x61a31019a1842201113181145041041 8
    ra170Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
