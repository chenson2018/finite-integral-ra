/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S0N1.RA0003
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $3_{3}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra3`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra3 :
    IsoClass.HasLeastMask (s := 0) (n := 1)
      [13, 14]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra3)⟩⟧ 0x6f3e511 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $3_{3}$, a representation on 7 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra3Table : List (List (List ℕ)) :=
  [[[0x16], [0x2c], [0x58], [0x31], [0x62], [0x45], [0xb]],
   [[0x68], [0x51], [0x23], [0x46], [0xd], [0x1a], [0x34]]]

/-- The algebra $3_{3}$ is representable: the table `ra3Table` is a representation on 7 points,
which comes from a colouring of the group `Z7`. -/
theorem representable_ra3 : Representable (ComplexAlgebra ra3) :=
  IntegralAtom.representable_of_fastTable 0x6f3e511 7
    ra3Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S0N1
