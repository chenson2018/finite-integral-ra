/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2919
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2919_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2919`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2919 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2919)⟩⟧ 0xbb3bd0b1fdc43bddd13dcd5c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2919_{3013}$ is not representable: the list is a refutation. -/
theorem not_representable_ra2919 : ¬Representable (ComplexAlgebra ra2919) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 1 1, .witness 0 1 1 1, .witness 0 1 1 2, .witness 0 2 1 2, .drop 1,
     .witness 0 2 2 3, .drop 1, .witness 0 3 3 3, .drop 3, .witness 0 3 3 3, .drop 1,
     .witness 0 3 3 3, .drop 3, .witness 0 1 2 3, .drop 2, .witness 0 3 3 3, .drop 3,
     .witness 0 3 3 3, .drop 2, .witness 0 3 3 3, .drop 1, .witness 0 2 2 3, .drop 1,
     .witness 0 3 3 3, .drop 3, .witness 0 3 3 3, .drop 1, .witness 0 3 3 3, .witness 0 3 2 4,
     .drop 0, .witness 0 1 2 3, .drop 2, .witness 0 3 3 3, .drop 2, .witness 0 3 3 3, .drop 3,
     .witness 0 3 3 3]
    (by decide +kernel)

end RACatalog.S4N0
