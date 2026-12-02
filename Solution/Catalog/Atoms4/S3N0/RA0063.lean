/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0063
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $63_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra63`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra63 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra63)⟩⟧ 0x7ee8ebe4eef28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $63_{65}$, a representation on 20 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra63Table : List (List (List ℕ)) :=
  [[[0x4130e], [0xc3209], [0x4c39], [0xc827], [0x130e4], [0x3209c], [0x4c390], [0xc8270],
    [0x30e41], [0x209c3], [0xc3904], [0x8270c], [0xe413], [0x9c32], [0x3904c], [0x270c8],
    [0xe4130], [0x9c320], [0x904c3], [0x70c82]],
   [[0xb00b0], [0x34034], [0xc02c2], [0xd00d0], [0xb0b], [0x40343], [0x2c2c], [0xd0d], [0xb0b0],
    [0x3434], [0x2c2c0], [0xd0d0], [0xb0b00], [0x34340], [0xc2c02], [0xd0d00], [0xb00b],
    [0x43403], [0x2c02c], [0xd00d]],
   [[0xec40], [0x8dc0], [0x3b100], [0x23700], [0xec400], [0x8dc00], [0xb1003], [0x37002],
    [0xc400e], [0xdc008], [0x1003b], [0x70023], [0x400ec], [0xc008d], [0x3b1], [0x237], [0xec4],
    [0x8dc], [0x3b10], [0x2370]]]

/-- The algebra $63_{65}$ is representable: the table `ra63Table` is a representation on 20 points,
which comes from a colouring of the group `D20`. -/
theorem representable_ra63 : Representable (ComplexAlgebra ra63) :=
  IntegralAtom.representable_of_fastTable 0x7ee8ebe4eef28421 20
    ra63Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
