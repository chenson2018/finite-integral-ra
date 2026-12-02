/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0086
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $86_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra86`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra86 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra86)⟩⟧ 0x1f8421080444440436120460c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $86_{3013}$, a representation on 18 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra86Table : List (List (List ℕ)) :=
  [[[0x1040], [0x2080], [0x4100], [0x8200], [0x10400], [0x20800], [0x1001], [0x2002], [0x4004],
    [0x8008], [0x10010], [0x20020], [0x41], [0x82], [0x104], [0x208], [0x410], [0x820]],
   [[0x8008], [0x10010], [0x20020], [0x41], [0x82], [0x104], [0x208], [0x410], [0x820],
    [0x1040], [0x2080], [0x4100], [0x8200], [0x10400], [0x20800], [0x1001], [0x2002], [0x4004]],
   [[0x200], [0x400], [0x800], [0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000],
    [0x1], [0x2], [0x4], [0x8], [0x10], [0x20], [0x40], [0x80], [0x100]],
   [[0x36db6], [0x2db6d], [0x1b6db], [0x36db6], [0x2db6d], [0x1b6db], [0x36db6], [0x2db6d],
    [0x1b6db], [0x36db6], [0x2db6d], [0x1b6db], [0x36db6], [0x2db6d], [0x1b6db], [0x36db6],
    [0x2db6d], [0x1b6db]]]

/-- The algebra $86_{3013}$ is representable: the table `ra86Table` is a representation on 18
points, which comes from a colouring of the group `Z18`. -/
theorem representable_ra86 : Representable (ComplexAlgebra ra86) :=
  IntegralAtom.representable_of_fastTable 0x1f8421080444440436120460c5041041 18
    ra86Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
