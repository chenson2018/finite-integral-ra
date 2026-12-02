/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0011
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $11_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra11`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra11 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra11)⟩⟧ 0x7888876486728421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $11_{65}$, a representation on 18 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra11Table : List (List (List ℕ)) :=
  [[[0x1046], [0x2085], [0x4103], [0x8230], [0x10428], [0x20818], [0x1181], [0x2142], [0x40c4],
    [0x8c08], [0x10a10], [0x20620], [0x6041], [0x5082], [0x3104], [0x30208], [0x28410],
    [0x18820]],
   [[0x6180], [0x5140], [0x30c0], [0x30c00], [0x28a00], [0x18600], [0x6006], [0x5005], [0x3003],
    [0x30030], [0x28028], [0x18018], [0x186], [0x145], [0xc3], [0xc30], [0xa28], [0x618]],
   [[0x38e38], [0x38e38], [0x38e38], [0x71c7], [0x71c7], [0x71c7], [0x38e38], [0x38e38],
    [0x38e38], [0x71c7], [0x71c7], [0x71c7], [0x38e38], [0x38e38], [0x38e38], [0x71c7],
    [0x71c7], [0x71c7]]]

/-- The algebra $11_{65}$ is representable: the table `ra11Table` is a representation on 18 points,
which comes from a colouring of the group `Z6xZ3`. -/
theorem representable_ra11 : Representable (ComplexAlgebra ra11) :=
  IntegralAtom.representable_of_fastTable 0x7888876486728421 18
    ra11Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
