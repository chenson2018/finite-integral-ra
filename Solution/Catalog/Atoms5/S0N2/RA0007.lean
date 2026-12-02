/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0007
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $7_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra7`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra7 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra7)⟩⟧ 0x8090500c08241082c9042c905041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $7_{83}$, a representation on 9 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra7Table : List (List (List ℕ)) :=
  [[[0x92], [0x124], [0x49], [0x92], [0x124], [0x49], [0x92], [0x124], [0x49]],
   [[0x124], [0x49], [0x92], [0x124], [0x49], [0x92], [0x124], [0x49], [0x92]],
   [[0x8], [0x10], [0x20], [0x40], [0x80], [0x100], [0x1], [0x2], [0x4]],
   [[0x40], [0x80], [0x100], [0x1], [0x2], [0x4], [0x8], [0x10], [0x20]]]

/-- The algebra $7_{83}$ is representable: the table `ra7Table` is a representation on 9 points,
which comes from a colouring of the group `Z9`. -/
theorem representable_ra7 : Representable (ComplexAlgebra ra7) :=
  IntegralAtom.representable_of_fastTable 0x8090500c08241082c9042c905041041 9
    ra7Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S0N2
