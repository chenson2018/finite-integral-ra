/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0001
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $1_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1)⟩⟧ 0x40891008a0440a08091040c05041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $1_{83}$, a representation on 5 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra1Table : List (List (List ℕ)) :=
  [[[0x2], [0x4], [0x8], [0x10], [0x1]],
   [[0x10], [0x1], [0x2], [0x4], [0x8]],
   [[0x8], [0x10], [0x1], [0x2], [0x4]],
   [[0x4], [0x8], [0x10], [0x1], [0x2]]]

/-- The algebra $1_{83}$ is representable: the table `ra1Table` is a representation on 5 points,
which comes from a colouring of the group `Z5`. -/
theorem representable_ra1 : Representable (ComplexAlgebra ra1) :=
  IntegralAtom.representable_of_fastTable 0x40891008a0440a08091040c05041041 5
    ra1Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S0N2
