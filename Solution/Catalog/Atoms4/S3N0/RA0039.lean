/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0039
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $39_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra39`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra39 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra39)⟩⟧ 0x5a68a3c46c928421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $39_{65}$, a representation on 7 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra39Table : List (List (List ℕ)) :=
  [[[0x42], [0x5], [0xa], [0x14], [0x28], [0x50], [0x21]],
   [[0x18], [0x30], [0x60], [0x41], [0x3], [0x6], [0xc]],
   [[0x24], [0x48], [0x11], [0x22], [0x44], [0x9], [0x12]]]

/-- The algebra $39_{65}$ is representable: the table `ra39Table` is a representation on 7 points,
which comes from a colouring of the group `Z7`. -/
theorem representable_ra39 : Representable (ComplexAlgebra ra39) :=
  IntegralAtom.representable_of_fastTable 0x5a68a3c46c928421 7
    ra39Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
