/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1048
public import Solution.Theory.Distinct
public import Solution.Theory.RA1048.Nonrepresentable

/-!
# The integral relation algebra $1048_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1048`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1048 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1048)⟩⟧ 0x16eebd0fbb5646b47f11def7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1048_{1316}$ has no representation on any base. -/
theorem not_representable_ra1048 : ¬Representable (ComplexAlgebra ra1048) :=
  RA1048.not_representable

end RACatalog.S2N1
