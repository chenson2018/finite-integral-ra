/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S2N0.RA0007
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $7_{7}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra7`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra7 :
    IsoClass.HasLeastMask (s := 2) (n := 0)
      [13, 26, 17, 22]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra7)⟩⟧ 0x7d37511 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $7_{7}$, a representation on 9 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra7Table : List (List (List ℕ)) :=
  [[[0x4e], [0x95], [0x123], [0x71], [0xaa], [0x11c], [0x189], [0x152], [0xe4]],
   [[0x1b0], [0x168], [0xd8], [0x186], [0x145], [0xc3], [0x36], [0x2d], [0x1b]]]

/-- The algebra $7_{7}$ is representable: the table `ra7Table` is a representation on 9 points,
which comes from a colouring of the group `Z3xZ3`. -/
theorem representable_ra7 : Representable (ComplexAlgebra ra7) :=
  IntegralAtom.representable_of_fastTable 0x7d37511 9
    ra7Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N0
