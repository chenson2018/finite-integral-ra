/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1158
public import Solution.Theory.Distinct
public import Solution.Catalog.Atoms5.S2N1.RA1158.Part26

/-!
# The integral relation algebra $1158_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1158`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1158 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1158)⟩⟧ 0x16dbbd0dbade43adfe13dee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1158_{1316}$ is not representable: the 1594 lemmas of the parts `RA1158.Part0` to
`RA1158.Part26` are a refutation, and the last of them is the network on a single point. -/
theorem not_representable_ra1158 : ¬Representable (ComplexAlgebra ra1158) :=
  IntegralAtom.not_representable_of_dead (RA1158.dead26 (1, 0) (by decide))

end RACatalog.S2N1
