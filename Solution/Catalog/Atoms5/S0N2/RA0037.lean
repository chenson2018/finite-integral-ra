/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0037
public import Solution.Theory.Distinct
public import Solution.Theory.Refinement
public import Solution.Catalog.Atoms4.S1N1.RA0028

/-!
# The integral relation algebra $37_{83}$ is not representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra37`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra37 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra37)⟩⟧ 0x16cfbd0fbad643bdac91decf05041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $37_{83}$ is not representable: the list maps each atom to the atom above it of a
subalgebra, which is the algebra number 28 of type ⟨1, 1, 1⟩ and is not representable. -/
theorem not_representable_ra37 : ¬Representable (ComplexAlgebra ra37) :=
  IntegralAtom.not_representable_of_subalgebra S1N1.not_representable_ra28
    [0, 1, 1, 2, 3]
    (by decide +kernel)

end RACatalog.S0N2
