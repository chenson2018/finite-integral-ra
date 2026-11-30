/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0081
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $81_{83}$ is not representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra81`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra81 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra81)⟩⟧ 0xe3fbd03dbde47bdac93decf05041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $81_{83}$ is not representable: the list is a refutation. -/
theorem not_representable_ra81 : ¬Representable (ComplexAlgebra ra81) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 1 2, .witness 0 1 1 3, .witness 0 1 3 3, .witness 0 1 2 3, .witness 1 2 3 1]
    (by decide +kernel)

end RACatalog.S0N2
