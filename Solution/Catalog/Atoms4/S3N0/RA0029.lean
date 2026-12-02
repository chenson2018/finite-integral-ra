/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0029
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $29_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra29`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra29 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra29)⟩⟧ 0x926825a46af28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $29_{65}$, a representation on 9 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra29Table : List (List (List ℕ)) :=
  [[[0x4e], [0x95], [0x123], [0x71], [0xaa], [0x11c], [0x189], [0x152], [0xe4]],
   [[0x110], [0x60], [0x88], [0x84], [0x101], [0x42], [0x22], [0xc], [0x11]],
   [[0xa0], [0x108], [0x50], [0x102], [0x44], [0x81], [0x14], [0x21], [0xa]]]

/-- The algebra $29_{65}$ is representable: the table `ra29Table` is a representation on 9 points,
which comes from a colouring of the group `Z3xZ3`. -/
theorem representable_ra29 : Representable (ComplexAlgebra ra29) :=
  IntegralAtom.representable_of_fastTable 0x926825a46af28421 9
    ra29Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
