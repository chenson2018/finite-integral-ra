/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0060
public import Solution.Theory.Distinct
public import Solution.Theory.CircleTable

/-!
# The integral relation algebra $60_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra60`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra60 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra60)⟩⟧ 0x14fdb50fab8e45b8ef934efd85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $60_{83}$ is representable: the list gives a tree of circles, a representation on
the sequences with finite support of points of a dense subset of a circle, where the atom of two
sequences is given by the integer part of the clockwise distance of their points at the first index
where they differ, on a circle whose circumference is the length of the list. -/
theorem representable_ra60 : Representable (ComplexAlgebra ra60) :=
  IntegralAtom.representable_of_circleTable [3, 1, 2, 4] (by decide +kernel)

end RACatalog.S0N2
