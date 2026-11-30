/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0793
public import Solution.Theory.Distinct
public import Solution.Theory.Refinement
public import Solution.Catalog.Atoms4.S3N0.RA0038

/-!
# The integral relation algebra $793_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra793`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra793 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra793)⟩⟧ 0x16dab90dba5c42a47f139cf1c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $793_{1316}$ is not representable: the list maps each atom to the atom above it of a
subalgebra, which is the algebra number 38 of type ⟨1, 3, 0⟩ and is not representable. -/
theorem not_representable_ra793 : ¬Representable (ComplexAlgebra ra793) :=
  IntegralAtom.not_representable_of_subalgebra S3N0.not_representable_ra38
    [0, 1, 2, 3, 3]
    (by decide +kernel)

end RACatalog.S2N1
