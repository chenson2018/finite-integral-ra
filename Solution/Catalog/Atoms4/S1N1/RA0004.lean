/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0004
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $4_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra4`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra4 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra4)⟩⟧ 0x4388384484328421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $4_{37}$, a representation on 9 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra4Table : List (List (List ℕ)) :=
  [[[0x48], [0x90], [0x120], [0x41], [0x82], [0x104], [0x9], [0x12], [0x24]],
   [[0x92], [0x124], [0x49], [0x92], [0x124], [0x49], [0x92], [0x124], [0x49]],
   [[0x124], [0x49], [0x92], [0x124], [0x49], [0x92], [0x124], [0x49], [0x92]]]

/-- The algebra $4_{37}$ is representable: the table `ra4Table` is a representation on 9 points,
which comes from a colouring of the group `Z9`. -/
theorem representable_ra4 : Representable (ComplexAlgebra ra4) :=
  IntegralAtom.representable_of_fastTable 0x4388384484328421 9
    ra4Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S1N1
