/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2577
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2577_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2577`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2577 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2577)⟩⟧ 0x1333bd031fde43bddd13ded7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2577_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2577 : ¬Representable (ComplexAlgebra ra2577) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o244000020320000430100004210, 0, 1, 2, 4, []⟩,
     ⟨5, 0o223300020442000240410003440100032110, 0, 1, 2, 3, []⟩,
     ⟨5, 0o223400020442000240410003440100042110, 0, 1, 2, 3, []⟩,
     ⟨5, 0o223300020442000240410003440200032120, 0, 1, 2, 3, []⟩,
     ⟨5, 0o223400020442000240410003440200042120, 0, 1, 2, 3, []⟩,
     ⟨4, 0o224000020310000230200004120, 0, 1, 4, 3, [(4, [3, 4, 1, 0]), (3, [2, 4, 0, 3, 1]),
      (1, [2, 4, 0, 3, 1])]⟩,
     ⟨4, 0o224000020410000240200004120, 0, 1, 4, 3, [(5, [3, 4, 1, 0]), (3, [2, 4, 0, 3, 1]),
      (1, [2, 4, 0, 3, 1])]⟩,
     ⟨3, 0o210000020400000140, 0, 1, 2, 2, [(1, [0, 3, 2, 1]), (0, [2, 1, 0, 3])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 4, [(0, [1, 2, 0])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
