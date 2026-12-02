/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S2N0.RA0006
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $6_{7}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra6`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra6 :
    IsoClass.HasLeastMask (s := 2) (n := 0)
      [13, 26, 17, 22]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra6)⟩⟧ 0x3d37511 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $6_{7}$, a representation on 8 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra6Table : List (List (List ℕ)) :=
  [[[0xc6], [0x8d], [0x1b], [0x36], [0x6c], [0xd8], [0xb1], [0x63]],
   [[0x38], [0x70], [0xe0], [0xc1], [0x83], [0x7], [0xe], [0x1c]]]

/-- The algebra $6_{7}$ is representable: the table `ra6Table` is a representation on 8 points,
which comes from a colouring of the group `Z8`. -/
theorem representable_ra6 : Representable (ComplexAlgebra ra6) :=
  IntegralAtom.representable_of_fastTable 0x3d37511 8
    ra6Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N0
