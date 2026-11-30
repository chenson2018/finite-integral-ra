/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0724
public import Solution.Theory.Distinct
public import Solution.Catalog.Atoms5.S2N1.RA0724.Part10

/-!
# The integral relation algebra $724_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra724`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra724 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra724)⟩⟧ 0x1aedbd0fe9d6459dfe11dee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $724_{1316}$ is not representable: the 157 lemmas of the parts `RA724.Part0` to
`RA724.Part10` are a refutation, and the last of them is the network on a single point. -/
theorem not_representable_ra724 : ¬Representable (ComplexAlgebra ra724) :=
  IntegralAtom.not_representable_of_dead (RA724.dead10 (1, 0) (by decide))

end RACatalog.S2N1
