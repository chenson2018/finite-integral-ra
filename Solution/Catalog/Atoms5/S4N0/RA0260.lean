/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0260
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $260_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra260`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra260 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra260)⟩⟧ 0x19818d08044441857f10c4f5c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $260_{3013}$, a representation on 24 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra260Table : List (List (List ℕ)) :=
  [[[0x860c2e], [0x1c094d], [0x29038b], [0x430617], [0x60c2e8], [0xc094d1], [0x9038b2],
    [0x306174], [0xc2e86], [0x94d1c], [0x38b29], [0x61743], [0xc2e860], [0x94d1c0], [0x38b290],
    [0x617430], [0x2e860c], [0x4d1c09], [0x8b2903], [0x174306], [0xe860c2], [0xd1c094],
    [0xb29038], [0x743061]],
   [[0x38b290], [0x617430], [0xc2e860], [0x94d1c0], [0x8b2903], [0x174306], [0x2e860c],
    [0x4d1c09], [0xb29038], [0x743061], [0xe860c2], [0xd1c094], [0x29038b], [0x430617],
    [0x860c2e], [0x1c094d], [0x9038b2], [0x306174], [0x60c2e8], [0xc094d1], [0x38b29],
    [0x61743], [0xc2e86], [0x94d1c]],
   [[0x4000], [0x8000], [0x1000], [0x2000], [0x40000], [0x80000], [0x10000], [0x20000],
    [0x400000], [0x800000], [0x100000], [0x200000], [0x4], [0x8], [0x1], [0x2], [0x40], [0x80],
    [0x10], [0x20], [0x400], [0x800], [0x100], [0x200]],
   [[0x410140], [0x820280], [0x140410], [0x280820], [0x101404], [0x202808], [0x404101],
    [0x808202], [0x14041], [0x28082], [0x41014], [0x82028], [0x140410], [0x280820], [0x410140],
    [0x820280], [0x404101], [0x808202], [0x101404], [0x202808], [0x41014], [0x82028], [0x14041],
    [0x28082]]]

/-- The algebra $260_{3013}$ is representable: the table `ra260Table` is a representation on 24
points, which comes from a colouring of the group `Z6xZ4`. -/
theorem representable_ra260 : Representable (ComplexAlgebra ra260) :=
  IntegralAtom.representable_of_fastTable 0x19818d08044441857f10c4f5c5041041 24
    ra260Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
