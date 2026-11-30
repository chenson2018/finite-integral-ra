/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1688
public import Solution.Theory.Distinct
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part17

/-!
# The integral relation algebra $1688_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1688`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1688 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1688)⟩⟧ 0xf95bd091dde459ddd13ded7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1688_{3013}$ is not representable: the 46 lemmas of the parts `RA1688.Part0` to
`RA1688.Part17` are a refutation, and the last of them is the network on a single point. -/
theorem not_representable_ra1688 : ¬Representable (ComplexAlgebra ra1688) :=
  IntegralAtom.not_representable_of_dead (RA1688.dead17 (1, 0) (by decide))

end RACatalog.S4N0
