/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms2.S1N0.RA0001
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $1_{2}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1 :
    IsoClass.HasLeastMask (s := 1) (n := 0)
      [7]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1)⟩⟧ 0x69 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $1_{2}$, a representation on 2 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra1Table : List (List (List ℕ)) :=
  [[[0x2], [0x1]]]

/-- The algebra $1_{2}$ is representable: the table `ra1Table` is a representation on 2 points,
which comes from a colouring of the group `Z2`. -/
theorem representable_ra1 : Representable (ComplexAlgebra ra1) :=
  IntegralAtom.representable_of_fastTable 0x69 2
    ra1Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S1N0
