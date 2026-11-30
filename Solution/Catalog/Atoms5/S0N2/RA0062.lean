/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0062
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $62_{83}$ is not representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra62`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra62 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra62)⟩⟧ 0xc3db503cb8e45b8ef934efd85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $62_{83}$ is not representable: the list is a refutation. -/
theorem not_representable_ra62 : ¬Representable (ComplexAlgebra ra62) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 1 2, .witness 0 1 1 1, .witness 0 1 2 2, .witness 1 2 4 4, .drop 0,
     .witness 1 2 3 4, .drop 1, .witness 0 1 4 3, .drop 0, .witness 1 2 3 4, .drop 3,
     .witness 0 1 4 3, .drop 1, .witness 0 1 3 4, .drop 2, .witness 0 2 3 4, .drop 0,
     .witness 1 2 3 4, .drop 1, .witness 0 1 4 3, .drop 0, .witness 1 2 3 4, .witness 0 2 3 3,
     .drop 1, .witness 1 2 4 3, .drop 1, .witness 0 1 3 4, .drop 0, .witness 1 2 3 4, .drop 3,
     .witness 0 1 3 4, .drop 0, .witness 0 1 4 3, .drop 2, .witness 1 2 3 4, .drop 1,
     .witness 1 2 4 3, .drop 1, .witness 0 1 3 4, .drop 0, .witness 1 2 3 4]
    (by decide +kernel)

end RACatalog.S0N2
