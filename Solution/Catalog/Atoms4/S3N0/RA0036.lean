/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0036
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $36_{65}$ is not representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra36`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra36 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra36)⟩⟧ 0xfac8a7c4cc328421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $36_{65}$ is not representable: the list is a refutation. -/
theorem not_representable_ra36 : ¬Representable (ComplexAlgebra ra36) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 1 1, .witness 0 1 2 2, .witness 0 1 2 3, .witness 0 2 2 2]
    (by decide +kernel)

end RACatalog.S3N0
