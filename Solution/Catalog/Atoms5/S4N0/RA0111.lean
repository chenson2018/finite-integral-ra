/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0111
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $111_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra111`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra111 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra111)⟩⟧ 0xf842108154644143612066245041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $111_{3013}$, a representation on 14 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra111Table : List (List (List ℕ)) :=
  [[[0x1004], [0x2008], [0x11], [0x22], [0x44], [0x88], [0x110], [0x220], [0x440], [0x880],
    [0x1100], [0x2200], [0x401], [0x802]],
   [[0x140], [0x280], [0x500], [0xa00], [0x1400], [0x2800], [0x1001], [0x2002], [0x5], [0xa],
    [0x14], [0x28], [0x50], [0xa0]],
   [[0x410], [0x820], [0x1040], [0x2080], [0x101], [0x202], [0x404], [0x808], [0x1010],
    [0x2020], [0x41], [0x82], [0x104], [0x208]],
   [[0x2aaa], [0x1555], [0x2aaa], [0x1555], [0x2aaa], [0x1555], [0x2aaa], [0x1555], [0x2aaa],
    [0x1555], [0x2aaa], [0x1555], [0x2aaa], [0x1555]]]

/-- The algebra $111_{3013}$ is representable: the table `ra111Table` is a representation on 14
points, which comes from a colouring of the group `Z14`. -/
theorem representable_ra111 : Representable (ComplexAlgebra ra111) :=
  IntegralAtom.representable_of_fastTable 0xf842108154644143612066245041041 14
    ra111Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
