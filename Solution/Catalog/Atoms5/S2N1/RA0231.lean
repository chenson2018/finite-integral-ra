/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0231
public import Solution.Theory.Distinct
public import Solution.Theory.ProductDepthTree

/-!
# The integral relation algebra $231_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra231`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra231 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra231)⟩⟧ 0x10cd2d0fa0c24199fb104e77c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $231_{1316}$ is representable: it is the algebra of the tree with products of depths
of `Solution.Theory.ProductDepthTree`, a representation on the nodes of a tree with infinitely many
children per node, where the nonsymmetric atom is the order of the tree and two unrelated nodes are
labelled by the first or the second symmetric atom according as the product of their depths below
the place where they part is larger or smaller than a fixed cut. -/
theorem representable_ra231 : Representable (ComplexAlgebra ra231) :=
  IntegralAtom.representable_of_productDepthTree (by decide +kernel)

end RACatalog.S2N1
