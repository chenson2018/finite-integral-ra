/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1936
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $1936_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1936`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1936 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1936)⟩⟧ 0x113299033f5e42b45d119ed3c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $1936_{3013}$, a representation on 21 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra1936Table : List (List (List ℕ)) :=
  [[[0x130032], [0x60065], [0xc00ca], [0x180194], [0x100329], [0x653], [0xca6], [0x194c],
    [0x3298], [0x6530], [0xca60], [0x194c0], [0x32980], [0x65300], [0xca600], [0x194c00],
    [0x129801], [0x53003], [0xa6006], [0x14c00c], [0x98019]],
   [[0x49248], [0x92490], [0x124920], [0x49241], [0x92482], [0x124904], [0x49209], [0x92412],
    [0x124824], [0x49049], [0x92092], [0x124124], [0x48249], [0x90492], [0x120924], [0x41249],
    [0x82492], [0x104924], [0x9249], [0x12492], [0x24924]],
   [[0x82d04], [0x105a08], [0xb411], [0x16822], [0x2d044], [0x5a088], [0xb4110], [0x168220],
    [0xd0441], [0x1a0882], [0x141105], [0x8220b], [0x104416], [0x882d], [0x1105a], [0x220b4],
    [0x44168], [0x882d0], [0x1105a0], [0x20b41], [0x41682]],
   [[0x4080], [0x8100], [0x10200], [0x20400], [0x40800], [0x81000], [0x102000], [0x4001],
    [0x8002], [0x10004], [0x20008], [0x40010], [0x80020], [0x100040], [0x81], [0x102], [0x204],
    [0x408], [0x810], [0x1020], [0x2040]]]

/-- The algebra $1936_{3013}$ is representable: the table `ra1936Table` is a representation on 21
points, which comes from a colouring of the group `Z21`. -/
theorem representable_ra1936 : Representable (ComplexAlgebra ra1936) :=
  IntegralAtom.representable_of_fastTable 0x113299033f5e42b45d119ed3c5041041 21
    ra1936Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
