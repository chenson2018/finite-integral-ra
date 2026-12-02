/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0002
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $2_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2)⟩⟧ 0x7888834484328421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $2_{65}$, a representation on 12 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra2Table : List (List (List ℕ)) :=
  [[[0x110], [0x220], [0x440], [0x880], [0x101], [0x202], [0x404], [0x808], [0x11], [0x22],
    [0x44], [0x88]],
   [[0x444], [0x888], [0x111], [0x222], [0x444], [0x888], [0x111], [0x222], [0x444], [0x888],
    [0x111], [0x222]],
   [[0xaaa], [0x555], [0xaaa], [0x555], [0xaaa], [0x555], [0xaaa], [0x555], [0xaaa], [0x555],
    [0xaaa], [0x555]]]

/-- The algebra $2_{65}$ is representable: the table `ra2Table` is a representation on 12 points,
which comes from a colouring of the group `Z12`. -/
theorem representable_ra2 : Representable (ComplexAlgebra ra2) :=
  IntegralAtom.representable_of_fastTable 0x7888834484328421 12
    ra2Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
