/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0028
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $28_{37}$ is not representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra28`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra28 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra28)⟩⟧ 0xade8f6a46ef28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $28_{37}$ is not representable: the list is a refutation. -/
theorem not_representable_ra28 : ¬Representable (ComplexAlgebra ra28) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 1 1, .witness 0 1 2 2, .witness 0 1 2 3, .witness 1 3 3 1, .drop 0,
     .witness 1 3 2 2, .drop 1, .witness 0 3 2 2]
    (by decide +kernel)

end RACatalog.S1N1
