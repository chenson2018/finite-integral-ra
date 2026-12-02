/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0172
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $172_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra172`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra172 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra172)⟩⟧ 0x1eda310dfa1842201113181145041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $172_{1316}$, a representation on 12 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra172Table : List (List (List ℕ)) :=
  [[[0xa], [0x5], [0xa], [0x5], [0xa0], [0x50], [0xa0], [0x50], [0xa00], [0x500], [0xa00],
    [0x500]],
   [[0x4], [0x8], [0x1], [0x2], [0x40], [0x80], [0x10], [0x20], [0x400], [0x800], [0x100],
    [0x200]],
   [[0x630], [0x6c0], [0x9c0], [0x930], [0x306], [0xc06], [0xc09], [0x309], [0x63], [0x6c],
    [0x9c], [0x93]],
   [[0x9c0], [0x930], [0x630], [0x6c0], [0xc09], [0x309], [0x306], [0xc06], [0x9c], [0x93],
    [0x63], [0x6c]]]

/-- The algebra $172_{1316}$ is representable: the table `ra172Table` is a representation on 12
points, which comes from a colouring of the group `Z3:Z4`. -/
theorem representable_ra172 : Representable (ComplexAlgebra ra172) :=
  IntegralAtom.representable_of_fastTable 0x1eda310dfa1842201113181145041041 12
    ra172Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
