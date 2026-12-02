/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0169
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $169_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra169`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra169 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra169)⟩⟧ 0x14105044444410577104475c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $169_{3013}$, a representation on 20 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra169Table : List (List (List ℕ)) :=
  [[[0xc1b06], [0x8360d], [0x6c1b], [0xd836], [0x1b06c], [0x360d8], [0x6c1b0], [0xd8360],
    [0xb06c1], [0x60d83], [0xc1b06], [0x8360d], [0x6c1b], [0xd836], [0x1b06c], [0x360d8],
    [0x6c1b0], [0xd8360], [0xb06c1], [0x60d83]],
   [[0x360d8], [0x6c1b0], [0xd8360], [0xb06c1], [0x60d83], [0xc1b06], [0x8360d], [0x6c1b],
    [0xd836], [0x1b06c], [0x360d8], [0x6c1b0], [0xd8360], [0xb06c1], [0x60d83], [0xc1b06],
    [0x8360d], [0x6c1b], [0xd836], [0x1b06c]],
   [[0x8020], [0x10040], [0x20080], [0x40100], [0x80200], [0x401], [0x802], [0x1004], [0x2008],
    [0x4010], [0x8020], [0x10040], [0x20080], [0x40100], [0x80200], [0x401], [0x802], [0x1004],
    [0x2008], [0x4010]],
   [[0x400], [0x800], [0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000], [0x40000],
    [0x80000], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20], [0x40], [0x80], [0x100], [0x200]]]

/-- The algebra $169_{3013}$ is representable: the table `ra169Table` is a representation on 20
points, which comes from a colouring of the group `Z20`. -/
theorem representable_ra169 : Representable (ComplexAlgebra ra169) :=
  IntegralAtom.representable_of_fastTable 0x14105044444410577104475c5041041 20
    ra169Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
