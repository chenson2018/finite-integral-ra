/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0760
public import Solution.Theory.Distinct
public import Solution.Theory.RA760.Nonrepresentable

/-!
# The integral relation algebra $760_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra760`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra760 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra760)⟩⟧ 0x1afdbd0fe9de459dfe13dee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $760_{1316}$ has no representation on any base. -/
theorem not_representable_ra760 : ¬Representable (ComplexAlgebra ra760) :=
  RA760.not_representable

end RACatalog.S2N1
