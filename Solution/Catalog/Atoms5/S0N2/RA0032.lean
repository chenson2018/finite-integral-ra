/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0032
public import Solution.Theory.Distinct
public import Solution.Theory.WeightedTree

/-!
# The integral relation algebra $32_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra32`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra32 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra32)⟩⟧ 0x10cd2d0fa0c2411d6f90cafb85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $32_{83}$ is representable: it is the algebra of the weighted tree of
`Solution.Theory.WeightedTree`, a representation on the nodes of a tree with infinitely many
children per node, where of two unrelated nodes the one that is deeper below the place where they
part is the first of a pair labelled by a nonsymmetric atom, and the depth below a child is weighted
by a power of two that grows with the child. -/
theorem representable_ra32 : Representable (ComplexAlgebra ra32) :=
  IntegralAtom.representable_of_weightedTree (by decide +kernel)

end RACatalog.S0N2
