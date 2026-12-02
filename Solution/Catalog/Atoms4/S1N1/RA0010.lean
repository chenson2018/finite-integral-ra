/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0010
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $10_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra10`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra10 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra10)⟩⟧ 0x4128182422f28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $10_{37}$, a representation on 9 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra10Table : List (List (List ℕ)) :=
  [[[0x1b6], [0x16d], [0xdb], [0x1b6], [0x16d], [0xdb], [0x1b6], [0x16d], [0xdb]],
   [[0x8], [0x10], [0x20], [0x40], [0x80], [0x100], [0x1], [0x2], [0x4]],
   [[0x40], [0x80], [0x100], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20]]]

/-- The algebra $10_{37}$ is representable: the table `ra10Table` is a representation on 9 points,
which comes from a colouring of the group `Z9`. -/
theorem representable_ra10 : Representable (ComplexAlgebra ra10) :=
  IntegralAtom.representable_of_fastTable 0x4128182422f28421 9
    ra10Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S1N1
