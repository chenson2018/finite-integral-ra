/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0017
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $17_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra17`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra17 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra17)⟩⟧ 0x78a88524a2d28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $17_{65}$, a representation on 15 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra17Table : List (List (List ℕ)) :=
  [[[0x4a52], [0x14a5], [0x294a], [0x5294], [0x2529], [0x4a52], [0x14a5], [0x294a], [0x5294],
    [0x2529], [0x4a52], [0x14a5], [0x294a], [0x5294], [0x2529]],
   [[0x420], [0x840], [0x1080], [0x2100], [0x4200], [0x401], [0x802], [0x1004], [0x2008],
    [0x4010], [0x21], [0x42], [0x84], [0x108], [0x210]],
   [[0x318c], [0x6318], [0x4631], [0xc63], [0x18c6], [0x318c], [0x6318], [0x4631], [0xc63],
    [0x18c6], [0x318c], [0x6318], [0x4631], [0xc63], [0x18c6]]]

/-- The algebra $17_{65}$ is representable: the table `ra17Table` is a representation on 15 points,
which comes from a colouring of the group `Z15`. -/
theorem representable_ra17 : Representable (ComplexAlgebra ra17) :=
  IntegralAtom.representable_of_fastTable 0x78a88524a2d28421 15
    ra17Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
