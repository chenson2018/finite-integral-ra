/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2488
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2488_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2488`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2488 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2488)⟩⟧ 0x1736bd033fde46bcdd13ded7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2488_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2488 : ¬Representable (ComplexAlgebra ra2488) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o412000040210000120300002130, 0, 1, 2, 2, []⟩,
     ⟨4, 0o442000040210000420300002130, 0, 1, 2, 2, []⟩,
     ⟨5, 0o223300020332000230310003330100032110, 0, 1, 2, 4, []⟩,
     ⟨5, 0o223300020332000230310003330300032130, 0, 1, 2, 4, []⟩,
     ⟨5, 0o232400020134000310210002320100044110, 0, 1, 2, 3, [(3, [1, 5, 0, 4]), (2, [5, 4, 3, 0]),
      (2, [1, 5, 0, 4]), (2, [5, 3, 4, 0]), (1, [2, 5, 3, 1, 4]), (2, [1, 5, 0, 4]),
      (3, [1, 5, 0, 4]), (2, [5, 4, 3, 0]), (2, [5, 3, 4, 0]), (0, [2, 5, 3, 1, 4]),
      (3, [1, 5, 0, 4]), (2, [5, 3, 4, 0])]⟩,
     ⟨4, 0o441000040210000420300001130, 0, 1, 2, 2, [(0, [3, 4, 0, 2, 1])]⟩,
     ⟨3, 0o310000030200000120, 0, 1, 4, 4, [(0, [2, 1, 0, 3]), (4, [2, 1, 0, 3])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 3, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
