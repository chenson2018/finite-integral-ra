/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0016
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $16_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra16`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra16 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra16)⟩⟧ 0x83c2103c10844103312083145041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $16_{1316}$, a representation on 15 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra16Table : List (List (List ℕ)) :=
  [[[0x1008], [0x2010], [0x4020], [0x41], [0x82], [0x104], [0x208], [0x410], [0x820], [0x1040],
    [0x2080], [0x4100], [0x201], [0x402], [0x804]],
   [[0x240], [0x480], [0x900], [0x1200], [0x2400], [0x4800], [0x1001], [0x2002], [0x4004],
    [0x9], [0x12], [0x24], [0x48], [0x90], [0x120]],
   [[0x2492], [0x4924], [0x1249], [0x2492], [0x4924], [0x1249], [0x2492], [0x4924], [0x1249],
    [0x2492], [0x4924], [0x1249], [0x2492], [0x4924], [0x1249]],
   [[0x4924], [0x1249], [0x2492], [0x4924], [0x1249], [0x2492], [0x4924], [0x1249], [0x2492],
    [0x4924], [0x1249], [0x2492], [0x4924], [0x1249], [0x2492]]]

/-- The algebra $16_{1316}$ is representable: the table `ra16Table` is a representation on 15
points, which comes from a colouring of the group `Z15`. -/
theorem representable_ra16 : Representable (ComplexAlgebra ra16) :=
  IntegralAtom.representable_of_fastTable 0x83c2103c10844103312083145041041 15
    ra16Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
