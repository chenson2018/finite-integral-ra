/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0005
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $5_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra5`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra5 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra5)⟩⟧ 0xf888834484128421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $5_{65}$, a representation on 12 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra5Table : List (List (List ℕ)) :=
  [[[0x40], [0x80], [0x100], [0x200], [0x400], [0x800], [0x1], [0x2], [0x4], [0x8], [0x10],
    [0x20]],
   [[0x208], [0x410], [0x820], [0x41], [0x82], [0x104], [0x208], [0x410], [0x820], [0x41],
    [0x82], [0x104]],
   [[0xdb6], [0xb6d], [0x6db], [0xdb6], [0xb6d], [0x6db], [0xdb6], [0xb6d], [0x6db], [0xdb6],
    [0xb6d], [0x6db]]]

/-- The algebra $5_{65}$ is representable: the table `ra5Table` is a representation on 12 points,
which comes from a colouring of the group `Z12`. -/
theorem representable_ra5 : Representable (ComplexAlgebra ra5) :=
  IntegralAtom.representable_of_fastTable 0xf888834484128421 12
    ra5Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
