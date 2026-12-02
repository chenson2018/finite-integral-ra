/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0026
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $26_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra26`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra26 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra26)⟩⟧ 0x82c0502c10244101110421745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $26_{1316}$, a representation on 12 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra26Table : List (List (List ℕ)) :=
  [[[0xaaa], [0x555], [0xaaa], [0x555], [0xaaa], [0x555], [0xaaa], [0x555], [0xaaa], [0x555],
    [0xaaa], [0x555]],
   [[0x40], [0x80], [0x100], [0x200], [0x400], [0x800], [0x1], [0x2], [0x4], [0x8], [0x10],
    [0x20]],
   [[0x104], [0x208], [0x410], [0x820], [0x41], [0x82], [0x104], [0x208], [0x410], [0x820],
    [0x41], [0x82]],
   [[0x410], [0x820], [0x41], [0x82], [0x104], [0x208], [0x410], [0x820], [0x41], [0x82],
    [0x104], [0x208]]]

/-- The algebra $26_{1316}$ is representable: the table `ra26Table` is a representation on 12
points, which comes from a colouring of the group `Z12`. -/
theorem representable_ra26 : Representable (ComplexAlgebra ra26) :=
  IntegralAtom.representable_of_fastTable 0x82c0502c10244101110421745041041 12
    ra26Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
