/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1573
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1573_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1573`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1573 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1573)⟩⟧ 0xf95bd091ddc459dbe13dce4c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1573_{3013}$ is not representable: the list is a refutation. -/
theorem not_representable_ra1573 : ¬Representable (ComplexAlgebra ra1573) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 1 1, .witness 0 1 1 4, .witness 0 1 4 4, .witness 0 1 3 4, .witness 1 2 3 1,
     .witness 1 2 3 1]
    (by decide +kernel)

end RACatalog.S4N0
