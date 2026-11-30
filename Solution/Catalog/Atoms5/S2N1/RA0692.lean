/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0692
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $692_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra692`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra692 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra692)⟩⟧ 0x1aed9d0ee9d6459d9d11d6d7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $692_{1316}$ is not representable: the list is a refutation. -/
theorem not_representable_ra692 : ¬Representable (ComplexAlgebra ra692) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 2 2, .witness 0 1 2 3, .witness 1 2 2 4, .witness 2 3 2 2]
    (by decide +kernel)

end RACatalog.S2N1
