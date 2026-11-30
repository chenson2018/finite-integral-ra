/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0378
public import Solution.Theory.Distinct
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part12

/-!
# The integral relation algebra $378_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra378`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra378 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra378)⟩⟧ 0x1efb3d0dfbda47a9fb135e77c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $378_{1316}$ is not representable: the 79 lemmas of the parts `RA378.Part0` to
`RA378.Part12` are a refutation, and the last of them is the network on a single point. -/
theorem not_representable_ra378 : ¬Representable (ComplexAlgebra ra378) :=
  IntegralAtom.not_representable_of_dead (RA378.dead12 (1, 0) (by decide))

end RACatalog.S2N1
