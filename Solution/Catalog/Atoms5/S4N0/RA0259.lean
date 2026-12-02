/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0259
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $259_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra259`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra259 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra259)⟩⟧ 0x9818d08044441857f10c4f5c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $259_{3013}$, a representation on 16 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra259Table : List (List (List ℕ)) :=
  [[[0x5894], [0xa468], [0x6251], [0x91a2], [0x8945], [0x468a], [0x2516], [0x1a29], [0x9458],
    [0x68a4], [0x5162], [0xa291], [0x4589], [0x8a46], [0x1625], [0x291a]],
   [[0xa468], [0x5894], [0x91a2], [0x6251], [0x468a], [0x8945], [0x1a29], [0x2516], [0x68a4],
    [0x9458], [0xa291], [0x5162], [0x8a46], [0x4589], [0x291a], [0x1625]],
   [[0x2], [0x1], [0x8], [0x4], [0x20], [0x10], [0x80], [0x40], [0x200], [0x100], [0x800],
    [0x400], [0x2000], [0x1000], [0x8000], [0x4000]],
   [[0x300], [0x300], [0xc00], [0xc00], [0x3000], [0x3000], [0xc000], [0xc000], [0x3], [0x3],
    [0xc], [0xc], [0x30], [0x30], [0xc0], [0xc0]]]

/-- The algebra $259_{3013}$ is representable: the table `ra259Table` is a representation on 16
points, which comes from a colouring of the group `Z8xZ2`. -/
theorem representable_ra259 : Representable (ComplexAlgebra ra259) :=
  IntegralAtom.representable_of_fastTable 0x9818d08044441857f10c4f5c5041041 16
    ra259Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
