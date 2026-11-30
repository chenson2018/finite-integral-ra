/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0030
public import Solution.Theory.Distinct
public import Solution.Theory.NodeTable

/-!
# The integral relation algebra $30_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra30`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra30 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra30)⟩⟧ 0x10cd250fa08241186f904af985041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $30_{83}$ is representable: the table gives a representation on the nodes of a tree
with levels in the rational numbers, where the atom of two nodes is the entry of the table at their
digits at the first index where they differ, and the last row and column stand for the end of a
node. -/
theorem representable_ra30 : Representable (ComplexAlgebra ra30) :=
  IntegralAtom.representable_of_nodeTable
    [[0, 2, 1, 3],
     [1, 0, 2, 3],
     [2, 1, 0, 3],
     [4, 4, 4, 0]]
    (by decide +kernel)

end RACatalog.S0N2
