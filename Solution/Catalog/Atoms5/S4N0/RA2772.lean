/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2772
public import Solution.Theory.Distinct
public import Solution.Theory.Refinement
public import Solution.Catalog.Atoms4.S3N0.RA0060

/-!
# The integral relation algebra $2772_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2772`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2772 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2772)⟩⟧ 0x1fb6bd0b3f5e46b47f13def745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2772_{3013}$ is not representable: the list maps each atom to the atom above it of
a subalgebra, which is the algebra number 60 of type ⟨1, 3, 0⟩ and is not representable. -/
theorem not_representable_ra2772 : ¬Representable (ComplexAlgebra ra2772) :=
  IntegralAtom.not_representable_of_subalgebra S3N0.not_representable_ra60
    [0, 1, 2, 3, 3]
    (by decide +kernel)

end RACatalog.S4N0
