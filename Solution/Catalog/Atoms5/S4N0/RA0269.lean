/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0269
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $269_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra269`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra269 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra269)⟩⟧ 0x9818d0824c6418d9c10c6c645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $269_{3013}$, a representation on 16 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra269Table : List (List (List ℕ)) :=
  [[[0x4206], [0x8109], [0x819], [0x426], [0x2064], [0x1098], [0x8190], [0x4260], [0x642],
    [0x981], [0x1908], [0x2604], [0x6420], [0x9810], [0x9081], [0x6042]],
   [[0x2460], [0x1890], [0x9180], [0x6240], [0x4602], [0x8901], [0x1809], [0x2406], [0x6024],
    [0x9018], [0x8091], [0x4062], [0x246], [0x189], [0x918], [0x624]],
   [[0x1110], [0x2220], [0x4440], [0x8880], [0x1101], [0x2202], [0x4404], [0x8808], [0x1011],
    [0x2022], [0x4044], [0x8088], [0x111], [0x222], [0x444], [0x888]],
   [[0x8888], [0x4444], [0x2222], [0x1111], [0x8888], [0x4444], [0x2222], [0x1111], [0x8888],
    [0x4444], [0x2222], [0x1111], [0x8888], [0x4444], [0x2222], [0x1111]]]

/-- The algebra $269_{3013}$ is representable: the table `ra269Table` is a representation on 16
points, which comes from a colouring of the group `Z8xZ2`. -/
theorem representable_ra269 : Representable (ComplexAlgebra ra269) :=
  IntegralAtom.representable_of_fastTable 0x9818d0824c6418d9c10c6c645041041 16
    ra269Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
