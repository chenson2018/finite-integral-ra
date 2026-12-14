/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0365
public import Solution.Theory.Distinct
public import Solution.Theory.RA365

/-!
# The integral relation algebra $365_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra365`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra365 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra365)⟩⟧ 0x16fb3d0dbbda47a9fa135e6645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $365_{1316}$ is representable. The binary trees of `Solution.Theory.RA365` grow by
one leaf for each new witness. At each split the colors of the leaves determine the two bits that
label each pair across the split. -/
theorem representable_ra365 : Representable (ComplexAlgebra ra365) :=
  IntegralAtom.representable_of_tree365 (by decide +kernel)

end RACatalog.S2N1
