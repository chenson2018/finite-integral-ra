/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0041
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $41_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra41`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra41 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra41)⟩⟧ 0xf842508150244101112421745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $41_{3013}$, a representation on 20 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra41Table : List (List (List ℕ)) :=
  [[[0x94a52], [0x294a5], [0x5294a], [0xa5294], [0x4a529], [0x94a52], [0x294a5], [0x5294a],
    [0xa5294], [0x4a529], [0x94a52], [0x294a5], [0x5294a], [0xa5294], [0x4a529], [0x94a52],
    [0x294a5], [0x5294a], [0xa5294], [0x4a529]],
   [[0x400], [0x800], [0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000], [0x40000],
    [0x80000], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20], [0x40], [0x80], [0x100], [0x200]],
   [[0x8020], [0x10040], [0x20080], [0x40100], [0x80200], [0x401], [0x802], [0x1004], [0x2008],
    [0x4010], [0x8020], [0x10040], [0x20080], [0x40100], [0x80200], [0x401], [0x802], [0x1004],
    [0x2008], [0x4010]],
   [[0x6318c], [0xc6318], [0x8c631], [0x18c63], [0x318c6], [0x6318c], [0xc6318], [0x8c631],
    [0x18c63], [0x318c6], [0x6318c], [0xc6318], [0x8c631], [0x18c63], [0x318c6], [0x6318c],
    [0xc6318], [0x8c631], [0x18c63], [0x318c6]]]

/-- The algebra $41_{3013}$ is representable: the table `ra41Table` is a representation on 20
points, which comes from a colouring of the group `Z20`. -/
theorem representable_ra41 : Representable (ComplexAlgebra ra41) :=
  IntegralAtom.representable_of_fastTable 0xf842508150244101112421745041041 20
    ra41Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
