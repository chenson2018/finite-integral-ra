/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S2N0.RA0004
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $4_{7}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra4`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra4 :
    IsoClass.HasLeastMask (s := 2) (n := 0)
      [13, 26, 17, 22]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra4)⟩⟧ 0x7923511 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $4_{7}$, a representation on 9 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra4Table : List (List (List ℕ)) :=
  [[[0x48], [0x90], [0x120], [0x41], [0x82], [0x104], [0x9], [0x12], [0x24]],
   [[0x1b6], [0x16d], [0xdb], [0x1b6], [0x16d], [0xdb], [0x1b6], [0x16d], [0xdb]]]

/-- The algebra $4_{7}$ is representable: the table `ra4Table` is a representation on 9 points,
which comes from a colouring of the group `Z9`. -/
theorem representable_ra4 : Representable (ComplexAlgebra ra4) :=
  IntegralAtom.representable_of_fastTable 0x7923511 9
    ra4Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N0
