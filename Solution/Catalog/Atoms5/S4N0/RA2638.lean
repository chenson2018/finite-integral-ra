/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2638
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2638_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2638`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2638 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2638)⟩⟧ 0x1fb6b90b3f5e46b47f139ef3c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2638_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2638 : ¬Representable (ComplexAlgebra ra2638) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o134200010242000320410004440300022130, 0, 1, 2, 1, []⟩,
     ⟨5, 0o134200010242000320410004440400022140, 0, 1, 2, 1, []⟩,
     ⟨4, 0o212000020310000130200002120, 0, 1, 4, 4, [(1, [3, 4, 1, 0, 2]), (0, [0, 4, 2, 3, 1])]⟩,
     ⟨3, 0o220000020100000210, 0, 1, 2, 3, [(0, [0, 3, 1, 2])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 2, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
