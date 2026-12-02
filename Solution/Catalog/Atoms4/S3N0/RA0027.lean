/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0027
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $27_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra27`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra27 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra27)⟩⟧ 0x124827e44e728421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $27_{65}$, a representation on 10 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra27Table : List (List (List ℕ)) :=
  [[[0x306], [0x20d], [0x1b], [0x36], [0x6c], [0xd8], [0x1b0], [0x360], [0x2c1], [0x183]],
   [[0xd8], [0x1b0], [0x360], [0x2c1], [0x183], [0x306], [0x20d], [0x1b], [0x36], [0x6c]],
   [[0x20], [0x40], [0x80], [0x100], [0x200], [0x1], [0x2], [0x4], [0x8], [0x10]]]

/-- The algebra $27_{65}$ is representable: the table `ra27Table` is a representation on 10 points,
which comes from a colouring of the group `Z10`. -/
theorem representable_ra27 : Representable (ComplexAlgebra ra27) :=
  IntegralAtom.representable_of_fastTable 0x124827e44e728421 10
    ra27Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
