/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S0N1.RA0002
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $2_{3}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2 :
    IsoClass.HasLeastMask (s := 0) (n := 1)
      [13, 14]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2)⟩⟧ 0x230c511 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $2_{3}$, a representation on 3 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra2Table : List (List (List ℕ)) :=
  [[[0x2], [0x4], [0x1]],
   [[0x4], [0x1], [0x2]]]

/-- The algebra $2_{3}$ is representable: the table `ra2Table` is a representation on 3 points,
which comes from a colouring of the group `Z3`. -/
theorem representable_ra2 : Representable (ComplexAlgebra ra2) :=
  IntegralAtom.representable_of_fastTable 0x230c511 3
    ra2Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S0N1
