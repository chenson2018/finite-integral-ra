/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0168
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $168_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra168`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra168 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra168)⟩⟧ 0x114105044444410536104464c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $168_{3013}$, a representation on 18 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra168Table : List (List (List ℕ)) :=
  [[[0x14514], [0x28a28], [0x11451], [0x228a2], [0x5145], [0xa28a], [0x14514], [0x28a28],
    [0x11451], [0x228a2], [0x5145], [0xa28a], [0x14514], [0x28a28], [0x11451], [0x228a2],
    [0x5145], [0xa28a]],
   [[0x228a2], [0x5145], [0xa28a], [0x14514], [0x28a28], [0x11451], [0x228a2], [0x5145],
    [0xa28a], [0x14514], [0x28a28], [0x11451], [0x228a2], [0x5145], [0xa28a], [0x14514],
    [0x28a28], [0x11451]],
   [[0x8208], [0x10410], [0x20820], [0x1041], [0x2082], [0x4104], [0x8208], [0x10410],
    [0x20820], [0x1041], [0x2082], [0x4104], [0x8208], [0x10410], [0x20820], [0x1041], [0x2082],
    [0x4104]],
   [[0x1040], [0x2080], [0x4100], [0x8200], [0x10400], [0x20800], [0x1001], [0x2002], [0x4004],
    [0x8008], [0x10010], [0x20020], [0x41], [0x82], [0x104], [0x208], [0x410], [0x820]]]

/-- The algebra $168_{3013}$ is representable: the table `ra168Table` is a representation on 18
points, which comes from a colouring of the group `Z18`. -/
theorem representable_ra168 : Representable (ComplexAlgebra ra168) :=
  IntegralAtom.representable_of_fastTable 0x114105044444410536104464c5041041 18
    ra168Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
