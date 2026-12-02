/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0174
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $174_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra174`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra174 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra174)⟩⟧ 0x63e31039b18463032131820c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $174_{1316}$, a representation on 16 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra174Table : List (List (List ℕ)) :=
  [[[0x1110], [0x2220], [0x4440], [0x8880], [0x1101], [0x2202], [0x4404], [0x8808], [0x1011],
    [0x2022], [0x4044], [0x8088], [0x111], [0x222], [0x444], [0x888]],
   [[0x2222], [0x1111], [0x8888], [0x4444], [0x2222], [0x1111], [0x8888], [0x4444], [0x2222],
    [0x1111], [0x8888], [0x4444], [0x2222], [0x1111], [0x8888], [0x4444]],
   [[0x84c], [0x48c], [0x2130], [0x1230], [0x84c0], [0x48c0], [0x1302], [0x2301], [0x4c08],
    [0x8c04], [0x3021], [0x3012], [0xc084], [0xc048], [0x213], [0x123]],
   [[0xc480], [0xc840], [0x1203], [0x2103], [0x480c], [0x840c], [0x2031], [0x1032], [0x80c4],
    [0x40c8], [0x312], [0x321], [0xc48], [0xc84], [0x3120], [0x3210]]]

/-- The algebra $174_{1316}$ is representable: the table `ra174Table` is a representation on 16
points, which comes from a colouring of the group `Z8xZ2`. -/
theorem representable_ra174 : Representable (ComplexAlgebra ra174) :=
  IntegralAtom.representable_of_fastTable 0x63e31039b18463032131820c5041041 16
    ra174Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
