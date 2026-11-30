/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0040
public import Solution.Theory.Distinct
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part16

/-!
# The integral relation algebra $40_{83}$ is not representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra40`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra40 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra40)⟩⟧ 0x1ecfbd0ffad643bdcf91defe85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $40_{83}$ is not representable: the 120 lemmas of the parts `RA40.Part0` to
`RA40.Part16` are a refutation, and the last of them is the network on a single point. -/
theorem not_representable_ra40 : ¬Representable (ComplexAlgebra ra40) :=
  IntegralAtom.not_representable_of_dead (RA40.dead16 (1, 0) (by decide))

end RACatalog.S0N2
