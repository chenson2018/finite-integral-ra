/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1195
public import Solution.Theory.Distinct
public import Solution.Theory.Refinement
public import Solution.Catalog.Atoms4.S1N1.RA0028

/-!
# The integral relation algebra $1195_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1195`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1195 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1195)⟩⟧ 0x16cfbd0fbad643bddc11dec6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1195_{1316}$ is not representable: the list maps each atom to the atom above it of
a subalgebra, which is the algebra number 28 of type ⟨1, 1, 1⟩ and is not representable. -/
theorem not_representable_ra1195 : ¬Representable (ComplexAlgebra ra1195) :=
  IntegralAtom.not_representable_of_subalgebra S1N1.not_representable_ra28
    [0, 1, 1, 2, 3]
    (by decide +kernel)

end RACatalog.S2N1
