/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0010
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $10_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra10`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra10 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra10)⟩⟧ 0x7888836486728421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $10_{65}$, a representation on 16 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra10Table : List (List (List ℕ)) :=
  [[[0x5014], [0xa028], [0x4051], [0x80a2], [0x145], [0x28a], [0x514], [0xa28], [0x1450],
    [0x28a0], [0x5140], [0xa280], [0x4501], [0x8a02], [0x1405], [0x280a]],
   [[0x540], [0xa80], [0x1500], [0x2a00], [0x5400], [0xa800], [0x5001], [0xa002], [0x4005],
    [0x800a], [0x15], [0x2a], [0x54], [0xa8], [0x150], [0x2a0]],
   [[0xaaaa], [0x5555], [0xaaaa], [0x5555], [0xaaaa], [0x5555], [0xaaaa], [0x5555], [0xaaaa],
    [0x5555], [0xaaaa], [0x5555], [0xaaaa], [0x5555], [0xaaaa], [0x5555]]]

/-- The algebra $10_{65}$ is representable: the table `ra10Table` is a representation on 16 points,
which comes from a colouring of the group `Z16`. -/
theorem representable_ra10 : Representable (ComplexAlgebra ra10) :=
  IntegralAtom.representable_of_fastTable 0x7888836486728421 16
    ra10Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
