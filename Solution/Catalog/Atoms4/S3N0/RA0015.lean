/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0015
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $15_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra15`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra15 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra15)⟩⟧ 0x78a88124a2d28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $15_{65}$, a representation on 10 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra15Table : List (List (List ℕ)) :=
  [[[0x252], [0xa5], [0x14a], [0x294], [0x129], [0x252], [0xa5], [0x14a], [0x294], [0x129]],
   [[0x20], [0x40], [0x80], [0x100], [0x200], [0x1], [0x2], [0x4], [0x8], [0x10]],
   [[0x18c], [0x318], [0x231], [0x63], [0xc6], [0x18c], [0x318], [0x231], [0x63], [0xc6]]]

/-- The algebra $15_{65}$ is representable: the table `ra15Table` is a representation on 10 points,
which comes from a colouring of the group `Z10`. -/
theorem representable_ra15 : Representable (ComplexAlgebra ra15) :=
  IntegralAtom.representable_of_fastTable 0x78a88124a2d28421 10
    ra15Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
