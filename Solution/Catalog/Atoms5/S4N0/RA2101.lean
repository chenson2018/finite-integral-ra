/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2101
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2101_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2101`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2101 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2101)⟩⟧ 0x11329d0337d642bcbf11d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2101_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2101 : ¬Representable (ComplexAlgebra ra2101) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o231000020310000330200001120, 0, 1, 3, 3, []⟩,
     ⟨4, 0o413000040310000130200003120, 0, 1, 3, 3, []⟩,
     ⟨4, 0o323000030420000240100003210, 0, 1, 3, 4, []⟩,
     ⟨5, 0o233200020231000320210003320200021120, 0, 1, 3, 3, []⟩,
     ⟨4, 0o322000030410000240100002110, 0, 1, 3, 4, [(2, [0, 3, 2, 4])]⟩,
     ⟨5, 0o312400030431000140210002320100041110, 0, 1, 2, 3, [(2, [5, 2, 3, 1]), (2, [5, 2, 3, 1]),
      (2, [1, 0, 4, 5]), (2, [1, 0, 4, 5]), (4, [0, 5, 1, 2])]⟩,
     ⟨5, 0o333400030322000330210003220100042110, 0, 1, 2, 3, [(2, [0, 3, 1, 2, 5]),
      (5, [0, 5, 1, 2])]⟩,
     ⟨4, 0o334000030210000320100004110, 0, 1, 2, 3, [(0, [0, 2, 1, 4, 3]), (6, [0, 4, 1, 2])]⟩,
     ⟨4, 0o343000030220000420100003210, 0, 1, 4, 1, [(2, [4, 2, 1, 3, 0]), (5, [2, 4, 0, 3]),
      (3, [1, 0, 4, 2])]⟩,
     ⟨3, 0o410000040300000130, 0, 1, 2, 3, [(1, [2, 0, 3, 1]), (0, [0, 2, 3, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 3, 4, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
