/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0012
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $12_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra12`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra12 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra12)⟩⟧ 0xf888836486528421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $12_{65}$, a representation on 15 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra12Table : List (List (List ℕ)) :=
  [[[0x1008], [0x2010], [0x4020], [0x41], [0x82], [0x104], [0x208], [0x410], [0x820], [0x1040],
    [0x2080], [0x4100], [0x201], [0x402], [0x804]],
   [[0x240], [0x480], [0x900], [0x1200], [0x2400], [0x4800], [0x1001], [0x2002], [0x4004],
    [0x9], [0x12], [0x24], [0x48], [0x90], [0x120]],
   [[0x6db6], [0x5b6d], [0x36db], [0x6db6], [0x5b6d], [0x36db], [0x6db6], [0x5b6d], [0x36db],
    [0x6db6], [0x5b6d], [0x36db], [0x6db6], [0x5b6d], [0x36db]]]

/-- The algebra $12_{65}$ is representable: the table `ra12Table` is a representation on 15 points,
which comes from a colouring of the group `Z15`. -/
theorem representable_ra12 : Representable (ComplexAlgebra ra12) :=
  IntegralAtom.representable_of_fastTable 0xf888836486528421 15
    ra12Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
