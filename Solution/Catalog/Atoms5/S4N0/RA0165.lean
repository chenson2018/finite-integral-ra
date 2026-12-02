/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0165
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $165_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra165`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra165 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra165)⟩⟧ 0x1410504444441051410444445041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $165_{3013}$, a representation on 8 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra165Table : List (List (List ℕ)) :=
  [[[0x22], [0x11], [0x88], [0x44], [0x22], [0x11], [0x88], [0x44]],
   [[0x44], [0x88], [0x11], [0x22], [0x44], [0x88], [0x11], [0x22]],
   [[0x88], [0x44], [0x22], [0x11], [0x88], [0x44], [0x22], [0x11]],
   [[0x10], [0x20], [0x40], [0x80], [0x1], [0x2], [0x4], [0x8]]]

/-- The algebra $165_{3013}$ is representable: the table `ra165Table` is a representation on 8
points, which comes from a colouring of the group `Z4xZ2`. -/
theorem representable_ra165 : Representable (ComplexAlgebra ra165) :=
  IntegralAtom.representable_of_fastTable 0x1410504444441051410444445041041 8
    ra165Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
