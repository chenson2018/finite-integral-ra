/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0270
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $270_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra270`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra270 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra270)⟩⟧ 0x19818d0824c6418d9c10c6c645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $270_{3013}$, a representation on 24 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra270Table : List (List (List ℕ)) :=
  [[[0xa0280a], [0x405015], [0x80a02a], [0x14055], [0x280aa], [0x50154], [0xa02a8], [0x140550],
    [0x280aa0], [0x501540], [0xa02a80], [0x405501], [0x80aa02], [0x15405], [0x2a80a], [0x55014],
    [0xaa028], [0x154050], [0x2a80a0], [0x550140], [0xaa0280], [0x540501], [0xa80a02],
    [0x501405]],
   [[0xa82a0], [0x150540], [0x2a0a80], [0x541500], [0xa82a00], [0x505401], [0xa0a802],
    [0x415005], [0x82a00a], [0x54015], [0xa802a], [0x150054], [0x2a00a8], [0x540150],
    [0xa802a0], [0x500541], [0xa00a82], [0x401505], [0x802a0a], [0x5415], [0xa82a], [0x15054],
    [0x2a0a8], [0x54150]],
   [[0x41040], [0x82080], [0x104100], [0x208200], [0x410400], [0x820800], [0x41001], [0x82002],
    [0x104004], [0x208008], [0x410010], [0x820020], [0x40041], [0x80082], [0x100104],
    [0x200208], [0x400410], [0x800820], [0x1041], [0x2082], [0x4104], [0x8208], [0x10410],
    [0x20820]],
   [[0x514514], [0xa28a28], [0x451451], [0x8a28a2], [0x145145], [0x28a28a], [0x514514],
    [0xa28a28], [0x451451], [0x8a28a2], [0x145145], [0x28a28a], [0x514514], [0xa28a28],
    [0x451451], [0x8a28a2], [0x145145], [0x28a28a], [0x514514], [0xa28a28], [0x451451],
    [0x8a28a2], [0x145145], [0x28a28a]]]

/-- The algebra $270_{3013}$ is representable: the table `ra270Table` is a representation on 24
points, which comes from a colouring of the group `Z24`. -/
theorem representable_ra270 : Representable (ComplexAlgebra ra270) :=
  IntegralAtom.representable_of_fastTable 0x19818d0824c6418d9c10c6c645041041 24
    ra270Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
