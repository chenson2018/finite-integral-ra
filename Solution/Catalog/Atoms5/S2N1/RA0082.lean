/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0082
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $82_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra82`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra82 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra82)⟩⟧ 0x22c1102891044101111101145041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $82_{1316}$, a representation on 8 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra82Table : List (List (List ℕ)) :=
  [[[0x44], [0x88], [0x11], [0x22], [0x44], [0x88], [0x11], [0x22]],
   [[0x10], [0x20], [0x40], [0x80], [0x1], [0x2], [0x4], [0x8]],
   [[0x22], [0x44], [0x88], [0x11], [0x22], [0x44], [0x88], [0x11]],
   [[0x88], [0x11], [0x22], [0x44], [0x88], [0x11], [0x22], [0x44]]]

/-- The algebra $82_{1316}$ is representable: the table `ra82Table` is a representation on 8 points,
which comes from a colouring of the group `Z8`. -/
theorem representable_ra82 : Representable (ComplexAlgebra ra82) :=
  IntegralAtom.representable_of_fastTable 0x22c1102891044101111101145041041 8
    ra82Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S2N1
