/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0025
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $25_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra25`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra25 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra25)⟩⟧ 0x1248218448128421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $25_{65}$, a representation on 4 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra25Table : List (List (List ℕ)) :=
  [[[0x2], [0x1], [0x8], [0x4]],
   [[0x4], [0x8], [0x1], [0x2]],
   [[0x8], [0x4], [0x2], [0x1]]]

/-- The algebra $25_{65}$ is representable: the table `ra25Table` is a representation on 4 points,
which comes from a colouring of the group `Z2xZ2`. -/
theorem representable_ra25 : Representable (ComplexAlgebra ra25) :=
  IntegralAtom.representable_of_fastTable 0x1248218448128421 4
    ra25Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
