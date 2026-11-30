/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0796
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $796_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra796`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra796 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra796)⟩⟧ 0x1edeb90ffa5c42b45c139cc0c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $796_{1316}$ is not representable: the list is a refutation. -/
theorem not_representable_ra796 : ¬Representable (ComplexAlgebra ra796) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 1 1, .witness 0 1 2 3, .witness 0 1 4 2, .witness 0 3 4 2]
    (by decide +kernel)

end RACatalog.S2N1
