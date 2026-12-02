/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0053
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $53_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra53`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra53 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra53)⟩⟧ 0xfae8a5a4eaf28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $53_{65}$, a representation on 16 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra53Table : List (List (List ℕ)) :=
  [[[0xc286], [0x850d], [0xa1b], [0x1436], [0x286c], [0x50d8], [0xa1b0], [0x4361], [0x86c2],
    [0xd85], [0x1b0a], [0x3614], [0x6c28], [0xd850], [0xb0a1], [0x6143]],
   [[0x1110], [0x2220], [0x4440], [0x8880], [0x1101], [0x2202], [0x4404], [0x8808], [0x1011],
    [0x2022], [0x4044], [0x8088], [0x111], [0x222], [0x444], [0x888]],
   [[0x2c68], [0x58d0], [0xb1a0], [0x6341], [0xc682], [0x8d05], [0x1a0b], [0x3416], [0x682c],
    [0xd058], [0xa0b1], [0x4163], [0x82c6], [0x58d], [0xb1a], [0x1634]]]

/-- The algebra $53_{65}$ is representable: the table `ra53Table` is a representation on 16 points,
which comes from a colouring of the group `Z16`. -/
theorem representable_ra53 : Representable (ComplexAlgebra ra53) :=
  IntegralAtom.representable_of_fastTable 0xfae8a5a4eaf28421 16
    ra53Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
