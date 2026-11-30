/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1853
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1853_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1853`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1853 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1853)⟩⟧ 0x1fd5b90d5dde459dff139ef345041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1853_{3013}$ is not representable: the list is a refutation. -/
theorem not_representable_ra1853 : ¬Representable (ComplexAlgebra ra1853) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 1 1, .witness 0 1 1 3, .witness 1 2 4 4, .witness 0 3 1 3, .witness 0 3 1 3,
     .witness 0 3 1 3]
    (by decide +kernel)

end RACatalog.S4N0
