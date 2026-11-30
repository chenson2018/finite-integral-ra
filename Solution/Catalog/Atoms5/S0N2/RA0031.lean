/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0031
public import Solution.Theory.Distinct
public import Solution.Theory.LevelTable

/-!
# The integral relation algebra $31_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra31`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra31 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra31)⟩⟧ 0x10cd2d0fa0c2411d4f90cafa85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $31_{83}$ is representable: the table gives a representation on nodes of a tree with
levels in the rational numbers, no two with the same level, where the atom of two nodes is the entry
of the table at their digits at the first index where they differ and at the comparison of their
levels. The last row and column stand for the end of a node. -/
theorem representable_ra31 : Representable (ComplexAlgebra ra31) :=
  IntegralAtom.representable_of_levelTable
    [[0, 0, 1, 2, 3, 0],
     [1, 2, 0, 0, 3, 0],
     [0, 4, 0, 4, 0, 0]]
    (by decide +kernel)

end RACatalog.S0N2
