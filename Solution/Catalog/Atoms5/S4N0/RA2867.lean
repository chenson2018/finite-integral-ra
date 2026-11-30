/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2867
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2867_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2867`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2867 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2867)⟩⟧ 0x1fb6bd0b37d646bcff13d6f745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2867_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2867 : ¬Representable (ComplexAlgebra ra2867) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o324300030342000230410004440100032110, 0, 1, 3, 2, []⟩,
     ⟨5, 0o324300030342000230410004440400032140, 0, 1, 3, 2, []⟩,
     ⟨4, 0o123000010320000230300003230, 0, 1, 4, 4, [(1, [2, 4, 3, 0, 1]), (1, [3, 4, 2, 1, 0]),
      (0, [2, 4, 3, 0, 1])]⟩,
     ⟨3, 0o310000030200000120, 0, 1, 3, 3, [(0, [1, 3, 0, 2])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 3, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
