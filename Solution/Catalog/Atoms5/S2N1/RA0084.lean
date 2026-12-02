/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0084
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $84_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra84`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra84 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra84)⟩⟧ 0x1aec110ee91044101111101145041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $84_{1316}$, a representation on 16 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra84Table : List (List (List ℕ)) :=
  [[[0x104], [0x208], [0x401], [0x802], [0x1040], [0x2080], [0x4010], [0x8020], [0x401],
    [0x802], [0x104], [0x208], [0x4010], [0x8020], [0x1040], [0x2080]],
   [[0x400], [0x800], [0x100], [0x200], [0x4000], [0x8000], [0x1000], [0x2000], [0x4], [0x8],
    [0x1], [0x2], [0x40], [0x80], [0x10], [0x20]],
   [[0xc832], [0x6194], [0x32c8], [0x9461], [0x832c], [0x1946], [0x2c83], [0x4619], [0x32c8],
    [0x9461], [0xc832], [0x6194], [0x2c83], [0x4619], [0x832c], [0x1946]],
   [[0x32c8], [0x9461], [0xc832], [0x6194], [0x2c83], [0x4619], [0x832c], [0x1946], [0xc832],
    [0x6194], [0x32c8], [0x9461], [0x832c], [0x1946], [0x2c83], [0x4619]]]

/-- The algebra $84_{1316}$ is representable: the table `ra84Table` is a representation on 16
points, which comes from a colouring of the group `Z4:Z4`. -/
theorem representable_ra84 : Representable (ComplexAlgebra ra84) :=
  IntegralAtom.representable_of_fastTable 0x1aec110ee91044101111101145041041 16
    ra84Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
