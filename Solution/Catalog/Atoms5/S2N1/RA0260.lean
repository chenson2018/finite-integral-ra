/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0260
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $260_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra260`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra260 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra260)⟩⟧ 0x1aed3d0fe9d24599fb115e77c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $260_{1316}$ is not representable: the list is a refutation. -/
theorem not_representable_ra260 : ¬Representable (ComplexAlgebra ra260) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 1 1, .witness 0 1 2 4, .witness 0 1 3 2, .witness 0 1 3 3, .drop 1,
     .witness 0 2 4 4]
    (by decide +kernel)

end RACatalog.S2N1
