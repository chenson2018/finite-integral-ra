/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0193
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $193_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra193`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra193 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra193)⟩⟧ 0x1410504554641153610466645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $193_{3013}$, a representation on 14 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra193Table : List (List (List ℕ)) :=
  [[[0x2142], [0x285], [0x50a], [0xa14], [0x1428], [0x2850], [0x10a1], [0x2142], [0x285],
    [0x50a], [0xa14], [0x1428], [0x2850], [0x10a1]],
   [[0xc18], [0x1830], [0x3060], [0x20c1], [0x183], [0x306], [0x60c], [0xc18], [0x1830],
    [0x3060], [0x20c1], [0x183], [0x306], [0x60c]],
   [[0x1224], [0x2448], [0x891], [0x1122], [0x2244], [0x489], [0x912], [0x1224], [0x2448],
    [0x891], [0x1122], [0x2244], [0x489], [0x912]],
   [[0x80], [0x100], [0x200], [0x400], [0x800], [0x1000], [0x2000], [0x1], [0x2], [0x4], [0x8],
    [0x10], [0x20], [0x40]]]

/-- The algebra $193_{3013}$ is representable: the table `ra193Table` is a representation on 14
points, which comes from a colouring of the group `Z14`. -/
theorem representable_ra193 : Representable (ComplexAlgebra ra193) :=
  IntegralAtom.representable_of_fastTable 0x1410504554641153610466645041041 14
    ra193Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
