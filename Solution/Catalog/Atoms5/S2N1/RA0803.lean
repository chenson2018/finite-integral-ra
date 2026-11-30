/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0803
public import Solution.Theory.Distinct
public import Solution.Catalog.Atoms5.S2N1.RA0803.Part7

/-!
# The integral relation algebra $803_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra803`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra803 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra803)⟩⟧ 0x16feb90fbb5c46b45c139cc0c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $803_{1316}$ is not representable: the 26 lemmas of the parts `RA803.Part0` to
`RA803.Part7` are a refutation, and the last of them is the network on a single point. -/
theorem not_representable_ra803 : ¬Representable (ComplexAlgebra ra803) :=
  IntegralAtom.not_representable_of_dead (RA803.dead7 (1, 0) (by decide))

end RACatalog.S2N1
