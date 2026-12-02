/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0087
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $87_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra87`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra87 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra87)⟩⟧ 0xf8421080444440477120471c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $87_{3013}$, a representation on 20 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra87Table : List (List (List ℕ)) :=
  [[[0x50014], [0xa0028], [0x40051], [0x800a2], [0x145], [0x28a], [0x514], [0xa28], [0x1450],
    [0x28a0], [0x5140], [0xa280], [0x14500], [0x28a00], [0x51400], [0xa2800], [0x45001],
    [0x8a002], [0x14005], [0x2800a]],
   [[0x5140], [0xa280], [0x14500], [0x28a00], [0x51400], [0xa2800], [0x45001], [0x8a002],
    [0x14005], [0x2800a], [0x50014], [0xa0028], [0x40051], [0x800a2], [0x145], [0x28a], [0x514],
    [0xa28], [0x1450], [0x28a0]],
   [[0x400], [0x800], [0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000], [0x40000],
    [0x80000], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20], [0x40], [0x80], [0x100], [0x200]],
   [[0xaaaaa], [0x55555], [0xaaaaa], [0x55555], [0xaaaaa], [0x55555], [0xaaaaa], [0x55555],
    [0xaaaaa], [0x55555], [0xaaaaa], [0x55555], [0xaaaaa], [0x55555], [0xaaaaa], [0x55555],
    [0xaaaaa], [0x55555], [0xaaaaa], [0x55555]]]

/-- The algebra $87_{3013}$ is representable: the table `ra87Table` is a representation on 20
points, which comes from a colouring of the group `Z20`. -/
theorem representable_ra87 : Representable (ComplexAlgebra ra87) :=
  IntegralAtom.representable_of_fastTable 0xf8421080444440477120471c5041041 20
    ra87Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
