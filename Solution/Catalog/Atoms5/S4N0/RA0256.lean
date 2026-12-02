/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0256
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $256_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra256`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra256 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra256)⟩⟧ 0x19818d08044441851c10c4c445041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $256_{3013}$, a representation on 12 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra256Table : List (List (List ℕ)) :=
  [[[0x406], [0x809], [0x19], [0x26], [0x64], [0x98], [0x190], [0x260], [0x640], [0x980],
    [0x901], [0x602]],
   [[0x260], [0x190], [0x980], [0x640], [0x602], [0x901], [0x809], [0x406], [0x26], [0x19],
    [0x98], [0x64]],
   [[0x80], [0x40], [0x200], [0x100], [0x800], [0x400], [0x2], [0x1], [0x8], [0x4], [0x20],
    [0x10]],
   [[0x918], [0x624], [0x462], [0x891], [0x189], [0x246], [0x624], [0x918], [0x891], [0x462],
    [0x246], [0x189]]]

/-- The algebra $256_{3013}$ is representable: the table `ra256Table` is a representation on 12
points, which comes from a colouring of the group `Z6xZ2`. -/
theorem representable_ra256 : Representable (ComplexAlgebra ra256) :=
  IntegralAtom.representable_of_fastTable 0x19818d08044441851c10c4c445041041 12
    ra256Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
