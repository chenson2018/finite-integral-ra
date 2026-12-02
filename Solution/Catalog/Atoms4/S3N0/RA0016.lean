/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0016
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $16_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra16`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra16 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra16)⟩⟧ 0x78a88124a2f28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $16_{65}$, a representation on 16 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra16Table : List (List (List ℕ)) :=
  [[[0xc6c6], [0x8d8d], [0x1b1b], [0x3636], [0x6c6c], [0xd8d8], [0xb1b1], [0x6363], [0xc6c6],
    [0x8d8d], [0x1b1b], [0x3636], [0x6c6c], [0xd8d8], [0xb1b1], [0x6363]],
   [[0x100], [0x200], [0x400], [0x800], [0x1000], [0x2000], [0x4000], [0x8000], [0x1], [0x2],
    [0x4], [0x8], [0x10], [0x20], [0x40], [0x80]],
   [[0x3838], [0x7070], [0xe0e0], [0xc1c1], [0x8383], [0x707], [0xe0e], [0x1c1c], [0x3838],
    [0x7070], [0xe0e0], [0xc1c1], [0x8383], [0x707], [0xe0e], [0x1c1c]]]

/-- The algebra $16_{65}$ is representable: the table `ra16Table` is a representation on 16 points,
which comes from a colouring of the group `Z16`. -/
theorem representable_ra16 : Representable (ComplexAlgebra ra16) :=
  IntegralAtom.representable_of_fastTable 0x78a88124a2f28421 16
    ra16Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
