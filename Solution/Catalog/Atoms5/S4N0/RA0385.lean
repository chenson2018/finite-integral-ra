/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0385
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $385_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra385`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra385 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra385)⟩⟧ 0x19c18d0c64c6418d9c10c6c645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $385_{3013}$, a representation on 18 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra385Table : List (List (List ℕ)) :=
  [[[0x28218], [0x18430], [0x30828], [0x10c5], [0x2183], [0x4146], [0x8628], [0x10c18],
    [0x20a30], [0x3141], [0x60c2], [0x5184], [0x18a08], [0x30610], [0x28c20], [0x5043],
    [0x3086], [0x6105]],
   [[0x10c20], [0x20a08], [0x8610], [0x6102], [0x5044], [0x3081], [0x30810], [0x28220],
    [0x18408], [0x4086], [0x1105], [0x2043], [0x20430], [0x8828], [0x10218], [0x2184], [0x4141],
    [0x10c2]],
   [[0x1046], [0x2085], [0x4103], [0x8230], [0x10428], [0x20818], [0x1181], [0x2142], [0x40c4],
    [0x8c08], [0x10a10], [0x20620], [0x6041], [0x5082], [0x3104], [0x30208], [0x28410],
    [0x18820]],
   [[0x6180], [0x5140], [0x30c0], [0x30c00], [0x28a00], [0x18600], [0x6006], [0x5005], [0x3003],
    [0x30030], [0x28028], [0x18018], [0x186], [0x145], [0xc3], [0xc30], [0xa28], [0x618]]]

/-- The algebra $385_{3013}$ is representable: the table `ra385Table` is a representation on 18
points, which comes from a colouring of the group `Z6xZ3`. -/
theorem representable_ra385 : Representable (ComplexAlgebra ra385) :=
  IntegralAtom.representable_of_fastTable 0x19c18d0c64c6418d9c10c6c645041041 18
    ra385Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
