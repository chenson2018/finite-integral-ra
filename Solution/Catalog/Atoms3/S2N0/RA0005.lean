/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S2N0.RA0005
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $5_{7}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra5`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra5 :
    IsoClass.HasLeastMask (s := 2) (n := 0)
      [13, 26, 17, 22]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra5)⟩⟧ 0x3d35511 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $5_{7}$, a representation on 5 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra5Table : List (List (List ℕ)) :=
  [[[0x12], [0x5], [0xa], [0x14], [0x9]],
   [[0xc], [0x18], [0x11], [0x3], [0x6]]]

/-- The algebra $5_{7}$ is representable: the table `ra5Table` is a representation on 5 points,
which comes from a colouring of the group `Z5`. -/
theorem representable_ra5 : Representable (ComplexAlgebra ra5) :=
  IntegralAtom.representable_of_fastTable 0x3d35511 5
    ra5Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N0
