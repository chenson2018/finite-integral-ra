/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0001
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $1_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1)⟩⟧ 0xf8421081d0844103212082045041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $1_{3013}$, a representation on 16 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra1Table : List (List (List ℕ)) :=
  [[[0x100], [0x200], [0x400], [0x800], [0x1000], [0x2000], [0x4000], [0x8000], [0x1], [0x2],
    [0x4], [0x8], [0x10], [0x20], [0x40], [0x80]],
   [[0x1010], [0x2020], [0x4040], [0x8080], [0x101], [0x202], [0x404], [0x808], [0x1010],
    [0x2020], [0x4040], [0x8080], [0x101], [0x202], [0x404], [0x808]],
   [[0x4444], [0x8888], [0x1111], [0x2222], [0x4444], [0x8888], [0x1111], [0x2222], [0x4444],
    [0x8888], [0x1111], [0x2222], [0x4444], [0x8888], [0x1111], [0x2222]],
   [[0xaaaa], [0x5555], [0xaaaa], [0x5555], [0xaaaa], [0x5555], [0xaaaa], [0x5555], [0xaaaa],
    [0x5555], [0xaaaa], [0x5555], [0xaaaa], [0x5555], [0xaaaa], [0x5555]]]

/-- The algebra $1_{3013}$ is representable: the table `ra1Table` is a representation on 16 points,
which comes from a colouring of the group `Z16`. -/
theorem representable_ra1 : Representable (ComplexAlgebra ra1) :=
  IntegralAtom.representable_of_fastTable 0xf8421081d0844103212082045041041 16
    ra1Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
