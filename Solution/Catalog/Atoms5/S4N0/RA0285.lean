/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0285
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $285_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra285`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra285 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra285)⟩⟧ 0xf85ad08044445857f12c4f5c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $285_{3013}$, a representation on 20 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra285Table : List (List (List ℕ)) :=
  [[[0x482e], [0x1048d], [0x8210b], [0x21047], [0x482e0], [0x48d1], [0x210b8], [0x10472],
    [0x82e04], [0x48d10], [0x10b82], [0x4721], [0x2e048], [0x8d104], [0xb821], [0x47210],
    [0xe0482], [0xd1048], [0xb8210], [0x72104]],
   [[0xb8210], [0x47210], [0x482e0], [0x48d10], [0x8210b], [0x72104], [0x82e04], [0x8d104],
    [0x210b8], [0x21047], [0x2e048], [0xd1048], [0x10b82], [0x10472], [0xe0482], [0x1048d],
    [0xb821], [0x4721], [0x482e], [0x48d1]],
   [[0x40000], [0x8000], [0x10], [0x200], [0x4], [0x80000], [0x100], [0x2000], [0x40], [0x8],
    [0x1000], [0x20000], [0x400], [0x80], [0x10000], [0x2], [0x4000], [0x800], [0x1], [0x20]],
   [[0x35c0], [0xa0960], [0x35c00], [0x960a0], [0x35c00], [0x960a], [0x5c003], [0x60a09],
    [0x5c003], [0x960a0], [0xc0035], [0xa096], [0xc0035], [0x60a09], [0x35c], [0xa0960],
    [0x35c], [0xa096], [0x35c0], [0x960a]]]

/-- The algebra $285_{3013}$ is representable: the table `ra285Table` is a representation on 20
points, which comes from a colouring of the group `Z5:Z4`. -/
theorem representable_ra285 : Representable (ComplexAlgebra ra285) :=
  IntegralAtom.representable_of_fastTable 0xf85ad08044445857f12c4f5c5041041 20
    ra285Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
