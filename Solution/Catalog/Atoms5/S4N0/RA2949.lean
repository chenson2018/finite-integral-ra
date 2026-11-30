/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2949
public import Solution.Theory.Distinct
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part25

/-!
# The integral relation algebra $2949_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2949`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2949 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2949)⟩⟧ 0x1bb3bd0b17d643bdff13d6f745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2949_{3013}$ is not representable: the 512 lemmas of the parts `RA2949.Part0` to
`RA2949.Part25` are a refutation, and the last of them is the network on a single point. -/
theorem not_representable_ra2949 : ¬Representable (ComplexAlgebra ra2949) :=
  IntegralAtom.not_representable_of_dead (RA2949.dead25 (1, 0) (by decide))

end RACatalog.S4N0
