/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S2N0.RA0003
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $3_{7}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra3`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra3 :
    IsoClass.HasLeastMask (s := 2) (n := 0)
      [13, 26, 17, 22]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra3)⟩⟧ 0x7921511 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $3_{7}$, a representation on 6 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra3Table : List (List (List ℕ)) :=
  [[[0x8], [0x10], [0x20], [0x1], [0x2], [0x4]],
   [[0x36], [0x2d], [0x1b], [0x36], [0x2d], [0x1b]]]

/-- The algebra $3_{7}$ is representable: the table `ra3Table` is a representation on 6 points,
which comes from a colouring of the group `Z6`. -/
theorem representable_ra3 : Representable (ComplexAlgebra ra3) :=
  IntegralAtom.representable_of_fastTable 0x7921511 6
    ra3Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N0
