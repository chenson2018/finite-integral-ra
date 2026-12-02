/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0124
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $124_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra124`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra124 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra124)⟩⟧ 0x1ac9110ce8904109b211102045041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $124_{1316}$, a representation on 24 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra124Table : List (List (List ℕ)) :=
  [[[0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000], [0x40000], [0x80000],
    [0x100000], [0x200000], [0x400000], [0x800000], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20],
    [0x40], [0x80], [0x100], [0x200], [0x400], [0x800]],
   [[0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa],
    [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555],
    [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa],
    [0x555555], [0xaaaaaa], [0x555555]],
   [[0x40514], [0x80a28], [0x101450], [0x2028a0], [0x405140], [0x80a280], [0x14501], [0x28a02],
    [0x51404], [0xa2808], [0x145010], [0x28a020], [0x514040], [0xa28080], [0x450101],
    [0x8a0202], [0x140405], [0x28080a], [0x501014], [0xa02028], [0x404051], [0x8080a2],
    [0x10145], [0x2028a]],
   [[0x514040], [0xa28080], [0x450101], [0x8a0202], [0x140405], [0x28080a], [0x501014],
    [0xa02028], [0x404051], [0x8080a2], [0x10145], [0x2028a], [0x40514], [0x80a28], [0x101450],
    [0x2028a0], [0x405140], [0x80a280], [0x14501], [0x28a02], [0x51404], [0xa2808], [0x145010],
    [0x28a020]]]

/-- The algebra $124_{1316}$ is representable: the table `ra124Table` is a representation on 24
points, which comes from a colouring of the group `Z24`. -/
theorem representable_ra124 : Representable (ComplexAlgebra ra124) :=
  IntegralAtom.representable_of_fastTable 0x1ac9110ce8904109b211102045041041 24
    ra124Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
