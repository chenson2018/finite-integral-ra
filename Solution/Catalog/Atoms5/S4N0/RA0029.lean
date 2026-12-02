/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0029
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $29_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra29`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra29 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra29)⟩⟧ 0xf8421081d0a441011120a1345041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $29_{3013}$, a representation on 20 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra29Table : List (List (List ℕ)) :=
  [[[0x41104], [0x82208], [0x4411], [0x8822], [0x11044], [0x22088], [0x44110], [0x88220],
    [0x10441], [0x20882], [0x41104], [0x82208], [0x4411], [0x8822], [0x11044], [0x22088],
    [0x44110], [0x88220], [0x10441], [0x20882]],
   [[0x400], [0x800], [0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000], [0x40000],
    [0x80000], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20], [0x40], [0x80], [0x100], [0x200]],
   [[0x14050], [0x280a0], [0x50140], [0xa0280], [0x40501], [0x80a02], [0x1405], [0x280a],
    [0x5014], [0xa028], [0x14050], [0x280a0], [0x50140], [0xa0280], [0x40501], [0x80a02],
    [0x1405], [0x280a], [0x5014], [0xa028]],
   [[0xaaaaa], [0x55555], [0xaaaaa], [0x55555], [0xaaaaa], [0x55555], [0xaaaaa], [0x55555],
    [0xaaaaa], [0x55555], [0xaaaaa], [0x55555], [0xaaaaa], [0x55555], [0xaaaaa], [0x55555],
    [0xaaaaa], [0x55555], [0xaaaaa], [0x55555]]]

/-- The algebra $29_{3013}$ is representable: the table `ra29Table` is a representation on 20
points, which comes from a colouring of the group `Z20`. -/
theorem representable_ra29 : Representable (ComplexAlgebra ra29) :=
  IntegralAtom.representable_of_fastTable 0xf8421081d0a441011120a1345041041 20
    ra29Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
