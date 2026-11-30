/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0434
public import Solution.Theory.Distinct
public import Solution.Catalog.Atoms5.S2N1.RA0434.Part9

/-!
# The integral relation algebra $434_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra434`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra434 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra434)⟩⟧ 0x10fdad0fa1ce459dfe12cee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $434_{1316}$ is not representable: the 30 lemmas of the parts `RA434.Part0` to
`RA434.Part9` are a refutation, and the last of them is the network on a single point. -/
theorem not_representable_ra434 : ¬Representable (ComplexAlgebra ra434) :=
  IntegralAtom.not_representable_of_dead (RA434.dead9 (1, 0) (by decide))

end RACatalog.S2N1
