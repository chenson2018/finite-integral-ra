/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0009
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $9_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra9`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra9 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra9)⟩⟧ 0x7888836486528421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $9_{65}$, a representation on 10 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra9Table : List (List (List ℕ)) :=
  [[[0x104], [0x208], [0x11], [0x22], [0x44], [0x88], [0x110], [0x220], [0x41], [0x82]],
   [[0x50], [0xa0], [0x140], [0x280], [0x101], [0x202], [0x5], [0xa], [0x14], [0x28]],
   [[0x2aa], [0x155], [0x2aa], [0x155], [0x2aa], [0x155], [0x2aa], [0x155], [0x2aa], [0x155]]]

/-- The algebra $9_{65}$ is representable: the table `ra9Table` is a representation on 10 points,
which comes from a colouring of the group `Z10`. -/
theorem representable_ra9 : Representable (ComplexAlgebra ra9) :=
  IntegralAtom.representable_of_fastTable 0x7888836486528421 10
    ra9Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
