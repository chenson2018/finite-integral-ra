/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0173
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $173_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra173`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra173 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra173)⟩⟧ 0x14105046446410555104657c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $173_{3013}$, a representation on 18 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra173Table : List (List (List ℕ)) :=
  [[[0x9c4e], [0x12a95], [0x24723], [0xe271], [0x154aa], [0x2391c], [0x31389], [0x2a552],
    [0x1c8e4], [0x9c4e], [0x12a95], [0x24723], [0xe271], [0x154aa], [0x2391c], [0x31389],
    [0x2a552], [0x1c8e4]],
   [[0x22110], [0xc060], [0x11088], [0x10884], [0x20301], [0x8442], [0x4422], [0x180c],
    [0x2211], [0x22110], [0xc060], [0x11088], [0x10884], [0x20301], [0x8442], [0x4422],
    [0x180c], [0x2211]],
   [[0x140a0], [0x21108], [0xa050], [0x20502], [0x8844], [0x10281], [0x2814], [0x4221],
    [0x140a], [0x140a0], [0x21108], [0xa050], [0x20502], [0x8844], [0x10281], [0x2814],
    [0x4221], [0x140a]],
   [[0x200], [0x400], [0x800], [0x1000], [0x2000], [0x4000], [0x8000], [0x10000], [0x20000],
    [0x1], [0x2], [0x4], [0x8], [0x10], [0x20], [0x40], [0x80], [0x100]]]

/-- The algebra $173_{3013}$ is representable: the table `ra173Table` is a representation on 18
points, which comes from a colouring of the group `Z6xZ3`. -/
theorem representable_ra173 : Representable (ComplexAlgebra ra173) :=
  IntegralAtom.representable_of_fastTable 0x14105046446410555104657c5041041 18
    ra173Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
