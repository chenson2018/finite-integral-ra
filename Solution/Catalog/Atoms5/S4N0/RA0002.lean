/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0002
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $2_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2)⟩⟧ 0xf8421081d08441032120820c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $2_{3013}$, a representation on 24 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra2Table : List (List (List ℕ)) :=
  [[[0x10100], [0x20200], [0x40400], [0x80800], [0x101000], [0x202000], [0x404000], [0x808000],
    [0x10001], [0x20002], [0x40004], [0x80008], [0x100010], [0x200020], [0x400040], [0x800080],
    [0x101], [0x202], [0x404], [0x808], [0x1010], [0x2020], [0x4040], [0x8080]],
   [[0x101010], [0x202020], [0x404040], [0x808080], [0x10101], [0x20202], [0x40404], [0x80808],
    [0x101010], [0x202020], [0x404040], [0x808080], [0x10101], [0x20202], [0x40404], [0x80808],
    [0x101010], [0x202020], [0x404040], [0x808080], [0x10101], [0x20202], [0x40404], [0x80808]],
   [[0x444444], [0x888888], [0x111111], [0x222222], [0x444444], [0x888888], [0x111111],
    [0x222222], [0x444444], [0x888888], [0x111111], [0x222222], [0x444444], [0x888888],
    [0x111111], [0x222222], [0x444444], [0x888888], [0x111111], [0x222222], [0x444444],
    [0x888888], [0x111111], [0x222222]],
   [[0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa],
    [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555],
    [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa], [0x555555], [0xaaaaaa],
    [0x555555], [0xaaaaaa], [0x555555]]]

/-- The algebra $2_{3013}$ is representable: the table `ra2Table` is a representation on 24 points,
which comes from a colouring of the group `Z24`. -/
theorem representable_ra2 : Representable (ComplexAlgebra ra2) :=
  IntegralAtom.representable_of_fastTable 0xf8421081d08441032120820c5041041 24
    ra2Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
