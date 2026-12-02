/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0048
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $48_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra48`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra48 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra48)⟩⟧ 0x8090500c0824109b210422645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $48_{1316}$, a representation on 12 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra48Table : List (List (List ℕ)) :=
  [[[0x444], [0x888], [0x111], [0x222], [0x444], [0x888], [0x111], [0x222], [0x444], [0x888],
    [0x111], [0x222]],
   [[0xaaa], [0x555], [0xaaa], [0x555], [0xaaa], [0x555], [0xaaa], [0x555], [0xaaa], [0x555],
    [0xaaa], [0x555]],
   [[0x10], [0x20], [0x40], [0x80], [0x100], [0x200], [0x400], [0x800], [0x1], [0x2], [0x4],
    [0x8]],
   [[0x100], [0x200], [0x400], [0x800], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20], [0x40],
    [0x80]]]

/-- The algebra $48_{1316}$ is representable: the table `ra48Table` is a representation on 12
points, which comes from a colouring of the group `Z12`. -/
theorem representable_ra48 : Representable (ComplexAlgebra ra48) :=
  IntegralAtom.representable_of_fastTable 0x8090500c0824109b210422645041041 12
    ra48Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
