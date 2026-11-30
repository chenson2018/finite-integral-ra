/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0027
public import Solution.Theory.Distinct
public import Solution.Theory.Refinement
public import Solution.Catalog.Atoms4.S1N1.RA0026

/-!
# The integral relation algebra $27_{83}$ is not representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra27`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra27 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra27)⟩⟧ 0x1ecb9d0cfad643adac91d6cf05041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $27_{83}$ is not representable: the list maps each atom to the atom above it of a
subalgebra, which is the algebra number 26 of type ⟨1, 1, 1⟩ and is not representable. -/
theorem not_representable_ra27 : ¬Representable (ComplexAlgebra ra27) :=
  IntegralAtom.not_representable_of_subalgebra S1N1.not_representable_ra26
    [0, 1, 1, 2, 3]
    (by decide +kernel)

end RACatalog.S0N2
