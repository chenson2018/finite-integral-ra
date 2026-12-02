/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0255
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $255_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra255`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra255 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra255)⟩⟧ 0x9818d08044441851c10c4c445041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $255_{3013}$, a representation on 8 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra255Table : List (List (List ℕ)) :=
  [[[0x82], [0x5], [0xa], [0x14], [0x28], [0x50], [0xa0], [0x41]],
   [[0x28], [0x50], [0xa0], [0x41], [0x82], [0x5], [0xa], [0x14]],
   [[0x10], [0x20], [0x40], [0x80], [0x1], [0x2], [0x4], [0x8]],
   [[0x44], [0x88], [0x11], [0x22], [0x44], [0x88], [0x11], [0x22]]]

/-- The algebra $255_{3013}$ is representable: the table `ra255Table` is a representation on 8
points, which comes from a colouring of the group `Z8`. -/
theorem representable_ra255 : Representable (ComplexAlgebra ra255) :=
  IntegralAtom.representable_of_fastTable 0x9818d08044441851c10c4c445041041 8
    ra255Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
