/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0021
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $21_{37}$ is not representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra21`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra21 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra21)⟩⟧ 0xafc8f6c4cc328421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $21_{37}$ is not representable: the list is a refutation. -/
theorem not_representable_ra21 : ¬Representable (ComplexAlgebra ra21) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 1 1, .witness 0 1 2 2, .witness 0 1 3 3, .witness 0 2 2 2]
    (by decide +kernel)

end RACatalog.S1N1
