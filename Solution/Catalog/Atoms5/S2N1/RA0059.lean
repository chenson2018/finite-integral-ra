/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0059
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $59_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra59`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra59 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra59)⟩⟧ 0x8090500c0824109b310423745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $59_{1316}$, a representation on 15 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra59Table : List (List (List ℕ)) :=
  [[[0x4a52], [0x14a5], [0x294a], [0x5294], [0x2529], [0x4a52], [0x14a5], [0x294a], [0x5294],
    [0x2529], [0x4a52], [0x14a5], [0x294a], [0x5294], [0x2529]],
   [[0x318c], [0x6318], [0x4631], [0xc63], [0x18c6], [0x318c], [0x6318], [0x4631], [0xc63],
    [0x18c6], [0x318c], [0x6318], [0x4631], [0xc63], [0x18c6]],
   [[0x20], [0x40], [0x80], [0x100], [0x200], [0x400], [0x800], [0x1000], [0x2000], [0x4000],
    [0x1], [0x2], [0x4], [0x8], [0x10]],
   [[0x400], [0x800], [0x1000], [0x2000], [0x4000], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20],
    [0x40], [0x80], [0x100], [0x200]]]

/-- The algebra $59_{1316}$ is representable: the table `ra59Table` is a representation on 15
points, which comes from a colouring of the group `Z15`. -/
theorem representable_ra59 : Representable (ComplexAlgebra ra59) :=
  IntegralAtom.representable_of_fastTable 0x8090500c0824109b310423745041041 15
    ra59Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
