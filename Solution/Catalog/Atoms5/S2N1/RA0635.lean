/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0635
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $635_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra635`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra635 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra635)⟩⟧ 0x12dd9d0ea8de419dbf13d6f745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $635_{1316}$ is not representable: the list is a refutation. -/
theorem not_representable_ra635 : ¬Representable (ComplexAlgebra ra635) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 1 1, .witness 0 1 1 2, .witness 1 2 3 4, .witness 0 3 1 2, .witness 0 3 1 2,
     .witness 0 3 1 2]
    (by decide +kernel)

end RACatalog.S2N1
