/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0054
public import Solution.Theory.Distinct
public import Solution.Theory.TreeTable

/-!
# The integral relation algebra $54_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra54`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra54 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra54)⟩⟧ 0x18fdad0fe1ce459dcf92cefe85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $54_{83}$ is representable: the table gives a representation on the sequences of
digits with finite support, where the atom of two sequences is the entry of the table at their
digits at the first index where they differ. -/
theorem representable_ra54 : Representable (ComplexAlgebra ra54) :=
  IntegralAtom.representable_of_treeTable
    [[0, 3, 1, 1, 4, 2, 2, 2, 4, 3],
     [4, 0, 1, 2, 3, 1, 2, 2, 3, 4],
     [2, 2, 0, 3, 1, 4, 3, 4, 1, 1],
     [2, 1, 4, 0, 2, 3, 4, 3, 1, 1],
     [3, 4, 2, 1, 0, 2, 2, 1, 3, 4],
     [1, 2, 3, 4, 1, 0, 4, 3, 2, 1],
     [1, 1, 4, 3, 1, 3, 0, 4, 2, 2],
     [1, 1, 3, 4, 2, 4, 3, 0, 1, 2],
     [3, 4, 2, 2, 4, 1, 1, 2, 0, 3],
     [4, 3, 2, 2, 3, 2, 1, 1, 4, 0]]
    (by decide +kernel)

end RACatalog.S0N2
