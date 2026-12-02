/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0060
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $60_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra60`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra60 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra60)⟩⟧ 0x8090500c0824109b3104237c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $60_{1316}$, a representation on 24 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra60Table : List (List (List ℕ)) :=
  [[[0xc6c6c6], [0x8d8d8d], [0x1b1b1b], [0x363636], [0x6c6c6c], [0xd8d8d8], [0xb1b1b1],
    [0x636363], [0xc6c6c6], [0x8d8d8d], [0x1b1b1b], [0x363636], [0x6c6c6c], [0xd8d8d8],
    [0xb1b1b1], [0x636363], [0xc6c6c6], [0x8d8d8d], [0x1b1b1b], [0x363636], [0x6c6c6c],
    [0xd8d8d8], [0xb1b1b1], [0x636363]],
   [[0x383838], [0x707070], [0xe0e0e0], [0xc1c1c1], [0x838383], [0x70707], [0xe0e0e],
    [0x1c1c1c], [0x383838], [0x707070], [0xe0e0e0], [0xc1c1c1], [0x838383], [0x70707],
    [0xe0e0e], [0x1c1c1c], [0x383838], [0x707070], [0xe0e0e0], [0xc1c1c1], [0x838383],
    [0x70707], [0xe0e0e], [0x1c1c1c]],
   [[0x100], [0x200], [0x400], [0x800], [0x1000], [0x2000], [0x4000], [0x8000], [0x10000],
    [0x20000], [0x40000], [0x80000], [0x100000], [0x200000], [0x400000], [0x800000], [0x1],
    [0x2], [0x4], [0x8], [0x10], [0x20], [0x40], [0x80]],
   [[0x10000], [0x20000], [0x40000], [0x80000], [0x100000], [0x200000], [0x400000], [0x800000],
    [0x1], [0x2], [0x4], [0x8], [0x10], [0x20], [0x40], [0x80], [0x100], [0x200], [0x400],
    [0x800], [0x1000], [0x2000], [0x4000], [0x8000]]]

/-- The algebra $60_{1316}$ is representable: the table `ra60Table` is a representation on 24
points, which comes from a colouring of the group `Z24`. -/
theorem representable_ra60 : Representable (ComplexAlgebra ra60) :=
  IntegralAtom.representable_of_fastTable 0x8090500c0824109b3104237c5041041 24
    ra60Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
