/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0003
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $3_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra3`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra3 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra3)⟩⟧ 0xf8421081d0844107212082045041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $3_{3013}$, a representation on 24 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra3Table : List (List (List ℕ)) :=
  [[[0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000], [0x40000], [0x80000],
    [0x100000], [0x200000], [0x400000], [0x800000], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20],
    [0x40], [0x80], [0x100], [0x200], [0x400], [0x800]],
   [[0x110110], [0x220220], [0x440440], [0x880880], [0x101101], [0x202202], [0x404404],
    [0x808808], [0x11011], [0x22022], [0x44044], [0x88088], [0x110110], [0x220220], [0x440440],
    [0x880880], [0x101101], [0x202202], [0x404404], [0x808808], [0x11011], [0x22022], [0x44044],
    [0x88088]],
   [[0x444444], [0x888888], [0x111111], [0x222222], [0x444444], [0x888888], [0x111111],
    [0x222222], [0x444444], [0x888888], [0x111111], [0x222222], [0x444444], [0x888888],
    [0x111111], [0x222222], [0x444444], [0x888888], [0x111111], [0x222222], [0x444444],
    [0x888888], [0x111111], [0x222222]],
   [[0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa],
    [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555],
    [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa],
    [0x555555], [0xaaaaaa], [0x555555]]]

/-- The algebra $3_{3013}$ is representable: the table `ra3Table` is a representation on 24 points,
which comes from a colouring of the group `Z24`. -/
theorem representable_ra3 : Representable (ComplexAlgebra ra3) :=
  IntegralAtom.representable_of_fastTable 0xf8421081d0844107212082045041041 24
    ra3Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
