/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0750
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $750_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra750`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra750 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra750)⟩⟧ 0x12fdbd0fa9de459dbe13dee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $750_{1316}$ is not representable: the list is a refutation. -/
theorem not_representable_ra750 : ¬Representable (ComplexAlgebra ra750) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 1 1, .witness 0 1 2 2, .witness 0 1 2 3, .witness 1 3 2 2, .drop 2,
     .witness 0 1 4 4, .drop 0, .witness 1 2 3 3, .witness 2 3 1 2, .drop 2, .witness 0 1 4 4,
     .drop 2, .witness 0 1 4 4, .drop 1, .witness 1 3 3 3, .drop 1, .witness 1 3 3 3]
    (by decide +kernel)

end RACatalog.S2N1
