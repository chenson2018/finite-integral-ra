/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1162
public import Solution.Theory.Distinct
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part130

/-!
# The integral relation algebra $1162_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1162`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1162 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1162)⟩⟧ 0x1edbbd0dfade43adfe13dee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1162_{1316}$ is not representable: the 3610 lemmas of the parts `RA1162.Part0` to
`RA1162.Part130` are a refutation, and the last of them is the network on a single point. -/
theorem not_representable_ra1162 : ¬Representable (ComplexAlgebra ra1162) :=
  IntegralAtom.not_representable_of_dead (RA1162.dead130 (1, 0) (by decide))

end RACatalog.S2N1
