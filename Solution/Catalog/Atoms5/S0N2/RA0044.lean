/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0044
public import Solution.Theory.Distinct
public import Solution.Theory.TreeTable

/-!
# The integral relation algebra $44_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra44`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra44 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra44)⟩⟧ 0x10fd250fa18a45186f924af985041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $44_{83}$ is representable: the table gives a representation on the sequences of
digits with finite support, where the atom of two sequences is the entry of the table at their
digits at the first index where they differ. -/
theorem representable_ra44 : Representable (ComplexAlgebra ra44) :=
  IntegralAtom.representable_of_treeTable
    [[0, 2, 1, 4, 3],
     [1, 0, 2, 4, 3],
     [2, 1, 0, 4, 3],
     [3, 3, 3, 0, 3],
     [4, 4, 4, 4, 0]]
    (by decide +kernel)

end RACatalog.S0N2
