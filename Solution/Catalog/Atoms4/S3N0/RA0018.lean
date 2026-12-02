/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0018
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $18_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra18`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra18 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra18)⟩⟧ 0x78a88524a2f28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $18_{65}$, a representation on 24 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra18Table : List (List (List ℕ)) :=
  [[[0xc6c6c6], [0x8d8d8d], [0x1b1b1b], [0x363636], [0x6c6c6c], [0xd8d8d8], [0xb1b1b1],
    [0x636363], [0xc6c6c6], [0x8d8d8d], [0x1b1b1b], [0x363636], [0x6c6c6c], [0xd8d8d8],
    [0xb1b1b1], [0x636363], [0xc6c6c6], [0x8d8d8d], [0x1b1b1b], [0x363636], [0x6c6c6c],
    [0xd8d8d8], [0xb1b1b1], [0x636363]],
   [[0x10100], [0x20200], [0x40400], [0x80800], [0x101000], [0x202000], [0x404000], [0x808000],
    [0x10001], [0x20002], [0x40004], [0x80008], [0x100010], [0x200020], [0x400040], [0x800080],
    [0x101], [0x202], [0x404], [0x808], [0x1010], [0x2020], [0x4040], [0x8080]],
   [[0x383838], [0x707070], [0xe0e0e0], [0xc1c1c1], [0x838383], [0x70707], [0xe0e0e],
    [0x1c1c1c], [0x383838], [0x707070], [0xe0e0e0], [0xc1c1c1], [0x838383], [0x70707],
    [0xe0e0e], [0x1c1c1c], [0x383838], [0x707070], [0xe0e0e0], [0xc1c1c1], [0x838383],
    [0x70707], [0xe0e0e], [0x1c1c1c]]]

/-- The algebra $18_{65}$ is representable: the table `ra18Table` is a representation on 24 points,
which comes from a colouring of the group `Z24`. -/
theorem representable_ra18 : Representable (ComplexAlgebra ra18) :=
  IntegralAtom.representable_of_fastTable 0x78a88524a2f28421 24
    ra18Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S3N0
