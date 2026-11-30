/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0561
public import Solution.Theory.Distinct
public import Solution.Theory.Refinement
public import Solution.Catalog.Atoms4.S3N0.RA0048

/-!
# The integral relation algebra $561_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra561`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra561 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra561)⟩⟧ 0x1aed990ee9d4459d9d1194d1c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $561_{1316}$ is not representable: the list maps each atom to the atom above it of a
subalgebra, which is the algebra number 48 of type ⟨1, 3, 0⟩ and is not representable. -/
theorem not_representable_ra561 : ¬Representable (ComplexAlgebra ra561) :=
  IntegralAtom.not_representable_of_subalgebra S3N0.not_representable_ra48
    [0, 3, 2, 1, 1]
    (by decide +kernel)

end RACatalog.S2N1
