/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0333
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $333_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra333`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra333 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra333)⟩⟧ 0x16df1d0ebada43b9bb13567745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $333_{1316}$ is not representable: the list is a refutation. -/
theorem not_representable_ra333 : ¬Representable (ComplexAlgebra ra333) :=
  IntegralAtom.not_representable_of_refutation
    [.witness 0 0 1 1, .witness 0 1 1 2, .witness 0 1 1 3, .witness 1 3 2 3, .witness 0 1 2 1,
     .drop 3, .witness 2 3 1 4, .drop 3, .witness 2 3 1 4, .witness 0 1 2 1, .drop 1,
     .witness 1 3 1 2, .drop 0, .witness 1 2 2 1, .witness 0 1 2 1, .witness 1 2 2 4, .drop 3,
     .witness 2 4 1 4, .witness 0 4 2 3, .drop 0, .witness 3 4 2 3, .drop 3, .witness 0 4 1 2,
     .witness 2 3 1 2, .drop 0, .witness 2 4 1 2, .drop 0, .witness 1 4 2 1]
    (by decide +kernel)

end RACatalog.S2N1
