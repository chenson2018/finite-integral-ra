/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0005
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $5_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra5`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra5 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra5)⟩⟧ 0xcf88fc4484128421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $5_{37}$, a representation on 14 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra5Table : List (List (List ℕ)) :=
  [[[0x80], [0x100], [0x200], [0x400], [0x800], [0x1000], [0x2000], [0x1], [0x2], [0x4], [0x8],
    [0x10], [0x20], [0x40]],
   [[0xb16], [0x162c], [0x2c58], [0x18b1], [0x3162], [0x22c5], [0x58b], [0xb16], [0x162c],
    [0x2c58], [0x18b1], [0x3162], [0x22c5], [0x58b]],
   [[0x3468], [0x28d1], [0x11a3], [0x2346], [0x68d], [0xd1a], [0x1a34], [0x3468], [0x28d1],
    [0x11a3], [0x2346], [0x68d], [0xd1a], [0x1a34]]]

/-- The algebra $5_{37}$ is representable: the table `ra5Table` is a representation on 14 points,
which comes from a colouring of the group `Z14`. -/
theorem representable_ra5 : Representable (ComplexAlgebra ra5) :=
  IntegralAtom.representable_of_fastTable 0xcf88fc4484128421 14
    ra5Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S1N1
