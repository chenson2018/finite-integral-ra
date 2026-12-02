/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1897
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $1897_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1897`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1897 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1897)⟩⟧ 0x11329903265442a45c1194c0c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $1897_{3013}$, a representation on 9 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra1897Table : List (List (List ℕ)) :=
  [[[0x6], [0x5], [0x3], [0x30], [0x28], [0x18], [0x180], [0x140], [0xc0]],
   [[0x48], [0x90], [0x120], [0x41], [0x82], [0x104], [0x9], [0x12], [0x24]],
   [[0x110], [0x60], [0x88], [0x84], [0x101], [0x42], [0x22], [0xc], [0x11]],
   [[0xa0], [0x108], [0x50], [0x102], [0x44], [0x81], [0x14], [0x21], [0xa]]]

/-- The algebra $1897_{3013}$ is representable: the table `ra1897Table` is a representation on 9
points, which comes from a colouring of the group `Z3xZ3`. -/
theorem representable_ra1897 : Representable (ComplexAlgebra ra1897) :=
  IntegralAtom.representable_of_fastTable 0x11329903265442a45c1194c0c5041041 9
    ra1897Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
