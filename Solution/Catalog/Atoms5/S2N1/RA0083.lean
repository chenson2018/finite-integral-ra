/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0083
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $83_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra83`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra83 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra83)⟩⟧ 0x22c1102891044105111101145041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $83_{1316}$, a representation on 12 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra83Table : List (List (List ℕ)) :=
  [[[0x444], [0x888], [0x111], [0x222], [0x444], [0x888], [0x111], [0x222], [0x444], [0x888],
    [0x111], [0x222]],
   [[0x110], [0x220], [0x440], [0x880], [0x101], [0x202], [0x404], [0x808], [0x11], [0x22],
    [0x44], [0x88]],
   [[0x222], [0x444], [0x888], [0x111], [0x222], [0x444], [0x888], [0x111], [0x222], [0x444],
    [0x888], [0x111]],
   [[0x888], [0x111], [0x222], [0x444], [0x888], [0x111], [0x222], [0x444], [0x888], [0x111],
    [0x222], [0x444]]]

/-- The algebra $83_{1316}$ is representable: the table `ra83Table` is a representation on 12
points, which comes from a colouring of the group `Z12`. -/
theorem representable_ra83 : Representable (ComplexAlgebra ra83) :=
  IntegralAtom.representable_of_fastTable 0x22c1102891044105111101145041041 12
    ra83Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
