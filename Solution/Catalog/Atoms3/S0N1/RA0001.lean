/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S0N1.RA0001
public import Solution.Theory.Distinct
public import Solution.Theory.Strategy

/-!
# The integral relation algebra $1_{3}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1 :
    IsoClass.HasLeastMask (s := 0) (n := 1)
      [13, 14]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1)⟩⟧ 0x4f3a511 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1_{3}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1 : Representable (ComplexAlgebra ra1) :=
  IntegralAtom.representable_of_strategy
    [[0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 2, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 1, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 1, 0, 2, 0],
     [0, 0, 0, 0, 2, 0, 0, 2, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 1, 1, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 2, 2],
     [0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 1, 0, 0, 1],
     [0, 0, 0, 0, 0, 1, 0, 2, 0]]
    (by decide +kernel)

end RACatalog.S0N1
