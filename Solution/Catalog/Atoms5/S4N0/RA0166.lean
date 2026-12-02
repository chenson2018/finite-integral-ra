/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0166
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $166_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra166`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra166 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra166)⟩⟧ 0x11410504444441051410444445041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $166_{3013}$, a representation on 12 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra166Table : List (List (List ℕ)) :=
  [[[0x222], [0x111], [0x888], [0x444], [0x222], [0x111], [0x888], [0x444], [0x222], [0x111],
    [0x888], [0x444]],
   [[0x444], [0x888], [0x111], [0x222], [0x444], [0x888], [0x111], [0x222], [0x444], [0x888],
    [0x111], [0x222]],
   [[0x888], [0x444], [0x222], [0x111], [0x888], [0x444], [0x222], [0x111], [0x888], [0x444],
    [0x222], [0x111]],
   [[0x110], [0x220], [0x440], [0x880], [0x101], [0x202], [0x404], [0x808], [0x11], [0x22],
    [0x44], [0x88]]]

/-- The algebra $166_{3013}$ is representable: the table `ra166Table` is a representation on 12
points, which comes from a colouring of the group `Z6xZ2`. -/
theorem representable_ra166 : Representable (ComplexAlgebra ra166) :=
  IntegralAtom.representable_of_fastTable 0x11410504444441051410444445041041 12
    ra166Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
