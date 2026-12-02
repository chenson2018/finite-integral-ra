/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0084
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $84_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra84`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra84 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra84)⟩⟧ 0x1f842108044444041412044045041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $84_{3013}$, a representation on 12 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra84Table : List (List (List ℕ)) :=
  [[[0x2], [0x1], [0x8], [0x4], [0x20], [0x10], [0x80], [0x40], [0x200], [0x100], [0x800],
    [0x400]],
   [[0x40], [0x80], [0x100], [0x200], [0x400], [0x800], [0x1], [0x2], [0x4], [0x8], [0x10],
    [0x20]],
   [[0x80], [0x40], [0x200], [0x100], [0x800], [0x400], [0x2], [0x1], [0x8], [0x4], [0x20],
    [0x10]],
   [[0xf3c], [0xf3c], [0xcf3], [0xcf3], [0x3cf], [0x3cf], [0xf3c], [0xf3c], [0xcf3], [0xcf3],
    [0x3cf], [0x3cf]]]

/-- The algebra $84_{3013}$ is representable: the table `ra84Table` is a representation on 12
points, which comes from a colouring of the group `Z6xZ2`. -/
theorem representable_ra84 : Representable (ComplexAlgebra ra84) :=
  IntegralAtom.representable_of_fastTable 0x1f842108044444041412044045041041 12
    ra84Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
