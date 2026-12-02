/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0091
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $91_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra91`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra91 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra91)⟩⟧ 0xf8421082446440455120653c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $91_{3013}$, a representation on 18 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra91Table : List (List (List ℕ)) :=
  [[[0x1046], [0x2085], [0x4103], [0x8230], [0x10428], [0x20818], [0x1181], [0x2142], [0x40c4],
    [0x8c08], [0x10a10], [0x20620], [0x6041], [0x5082], [0x3104], [0x30208], [0x28410],
    [0x18820]],
   [[0x4080], [0x1100], [0x2040], [0x20400], [0x8800], [0x10200], [0x2004], [0x4001], [0x1002],
    [0x10020], [0x20008], [0x8010], [0x102], [0x44], [0x81], [0x810], [0x220], [0x408]],
   [[0x2100], [0x4040], [0x1080], [0x10800], [0x20200], [0x8400], [0x4002], [0x1004], [0x2001],
    [0x20010], [0x8020], [0x10008], [0x84], [0x101], [0x42], [0x420], [0x808], [0x210]],
   [[0x38e38], [0x38e38], [0x38e38], [0x71c7], [0x71c7], [0x71c7], [0x38e38], [0x38e38],
    [0x38e38], [0x71c7], [0x71c7], [0x71c7], [0x38e38], [0x38e38], [0x38e38], [0x71c7],
    [0x71c7], [0x71c7]]]

/-- The algebra $91_{3013}$ is representable: the table `ra91Table` is a representation on 18
points, which comes from a colouring of the group `Z6xZ3`. -/
theorem representable_ra91 : Representable (ComplexAlgebra ra91) :=
  IntegralAtom.representable_of_fastTable 0xf8421082446440455120653c5041041 18
    ra91Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
