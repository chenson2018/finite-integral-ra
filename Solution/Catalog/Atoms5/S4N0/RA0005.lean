/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0005
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $5_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra5`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra5 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra5)⟩⟧ 0xf8421083d0844103212082045041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $5_{3013}$, a representation on 24 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra5Table : List (List (List ℕ)) :=
  [[[0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000], [0x40000], [0x80000],
    [0x100000], [0x200000], [0x400000], [0x800000], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20],
    [0x40], [0x80], [0x100], [0x200], [0x400], [0x800]],
   [[0x40040], [0x80080], [0x100100], [0x200200], [0x400400], [0x800800], [0x1001], [0x2002],
    [0x4004], [0x8008], [0x10010], [0x20020], [0x40040], [0x80080], [0x100100], [0x200200],
    [0x400400], [0x800800], [0x1001], [0x2002], [0x4004], [0x8008], [0x10010], [0x20020]],
   [[0x514514], [0xa28a28], [0x451451], [0x8a28a2], [0x145145], [0x28a28a], [0x514514],
    [0xa28a28], [0x451451], [0x8a28a2], [0x145145], [0x28a28a], [0x514514], [0xa28a28],
    [0x451451], [0x8a28a2], [0x145145], [0x28a28a], [0x514514], [0xa28a28], [0x451451],
    [0x8a28a2], [0x145145], [0x28a28a]],
   [[0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa],
    [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555],
    [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa],
    [0x555555], [0xaaaaaa], [0x555555]]]

/-- The algebra $5_{3013}$ is representable: the table `ra5Table` is a representation on 24 points,
which comes from a colouring of the group `Z24`. -/
theorem representable_ra5 : Representable (ComplexAlgebra ra5) :=
  IntegralAtom.representable_of_fastTable 0xf8421083d0844103212082045041041 24
    ra5Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
