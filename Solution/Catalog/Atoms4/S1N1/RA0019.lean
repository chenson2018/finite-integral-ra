/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0019
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $19_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra19`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra19 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra19)⟩⟧ 0xed48de8448128421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $19_{37}$, a representation on 8 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra19Table : List (List (List ℕ)) :=
  [[[0x10], [0x20], [0x40], [0x80], [0x1], [0x2], [0x4], [0x8]],
   [[0xe], [0x94], [0x38], [0x52], [0xe0], [0x49], [0x83], [0x25]],
   [[0xe0], [0x49], [0x83], [0x25], [0xe], [0x94], [0x38], [0x52]]]

/-- The algebra $19_{37}$ is representable: the table `ra19Table` is a representation on 8 points,
which comes from a colouring of the group `Q8`. -/
theorem representable_ra19 : Representable (ComplexAlgebra ra19) :=
  IntegralAtom.representable_of_fastTable 0xed48de8448128421 8
    ra19Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S1N1
