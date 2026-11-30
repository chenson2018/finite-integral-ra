/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2750
public import Solution.Theory.Distinct
public import Solution.Catalog.Atoms5.S4N0.RA2750.Part10

/-!
# The integral relation algebra $2750_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2750`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2750 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2750)⟩⟧ 0xfb6bd0b1f5e46b45d13ded745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2750_{3013}$ is not representable: the 36 lemmas of the parts `RA2750.Part0` to
`RA2750.Part10` are a refutation, and the last of them is the network on a single point. -/
theorem not_representable_ra2750 : ¬Representable (ComplexAlgebra ra2750) :=
  IntegralAtom.not_representable_of_dead (RA2750.dead10 (1, 0) (by decide))

end RACatalog.S4N0
