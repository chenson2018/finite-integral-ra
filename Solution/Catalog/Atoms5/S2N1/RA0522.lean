/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0522
public import Solution.Theory.Distinct
public import Solution.Theory.Refinement
public import Solution.Catalog.Atoms4.S3N0.RA0058

/-!
# The integral relation algebra $522_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra522`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra522 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra522)⟩⟧ 0x1afcbd0fe95e44943f13def745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $522_{1316}$ is not representable: the list maps each atom to the atom above it of a
subalgebra, which is the algebra number 58 of type ⟨1, 3, 0⟩ and is not representable. -/
theorem not_representable_ra522 : ¬Representable (ComplexAlgebra ra522) :=
  IntegralAtom.not_representable_of_subalgebra S3N0.not_representable_ra58
    [0, 1, 2, 3, 3]
    (by decide +kernel)

end RACatalog.S2N1
