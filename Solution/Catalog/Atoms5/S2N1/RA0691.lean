/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0691
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $691_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra691`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra691 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra691)⟩⟧ 0x1aed9d0ee9d6459d9d11d6d745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $691_{1316}$ is not representable: the list is a refutation. -/
theorem not_representable_ra691 : ¬Representable (ComplexAlgebra ra691) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 2 2, .witness 0 1 2 3, .witness 1 2 2 4, .witness 2 3 2 2]
    (by decide +kernel)

end RACatalog.S2N1
