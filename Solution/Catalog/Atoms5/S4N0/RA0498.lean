/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0498
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $498_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra498`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra498 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra498)⟩⟧ 0x311bd0135d6419dbf13d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $498_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra498 : ¬Representable (ComplexAlgebra ra498) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o231000020310000330200001120, 0, 1, 3, 3, []⟩,
     ⟨4, 0o213000020310000130200003120, 0, 1, 3, 3, []⟩,
     ⟨5, 0o322300030212000220310002130200032120, 0, 1, 3, 3, []⟩,
     ⟨4, 0o124000010310000230200004120, 0, 1, 3, 3, [(2, [3, 1, 2, 4])]⟩,
     ⟨4, 0o123000010420000240100003210, 0, 1, 3, 4, [(3, [2, 0, 3, 4])]⟩,
     ⟨5, 0o213400020321000130210003220100041110, 0, 1, 2, 3, [(4, [2, 1, 4, 5]),
      (2, [4, 3, 2, 5, 1]), (4, [0, 5, 1, 3]), (4, [0, 5, 1, 2])]⟩,
     ⟨5, 0o311300030142000110420001440100032210, 0, 1, 3, 4, [(5, [2, 0, 4, 5])]⟩,
     ⟨4, 0o322000030310000230100002110, 0, 1, 4, 4, [(0, [3, 4, 0, 1, 2]), (3, [0, 3, 2, 4])]⟩,
     ⟨4, 0o223000020320000230100003210, 0, 1, 1, 4, [(2, [4, 2, 0, 3, 1]), (4, [1, 3, 0, 4])]⟩,
     ⟨5, 0o141300010142000410410001440100032110, 0, 1, 3, 2, [(8, [3, 0, 4, 5]), (4, [0, 1, 3, 5]),
      (2, [5, 2, 1, 4, 0]), (5, [1, 5, 4, 3]), (5, [2, 5, 0, 1]), (5, [2, 5, 0, 1])]⟩,
     ⟨4, 0o312000030410000140100002110, 0, 1, 4, 4, [(0, [3, 4, 1, 0, 2]), (6, [0, 3, 2, 4])]⟩,
     ⟨4, 0o213000020310000130100003110, 0, 1, 2, 3, [(3, [0, 2, 1, 4]), (9, [0, 4, 2, 3]),
      (2, [0, 2, 4, 3])]⟩,
     ⟨4, 0o223000020310000230100003110, 0, 1, 3, 4, [(4, [2, 4, 0, 3])]⟩,
     ⟨4, 0o324000030310000230200004120, 0, 1, 3, 2, [(5, [4, 3, 2, 1]), (4, [0, 2, 1, 4])]⟩,
     ⟨3, 0o310000030100000110, 0, 1, 3, 2, [(2, [0, 2, 1, 3]), (1, [0, 1, 2, 3])]⟩,
     ⟨3, 0o320000030100000210, 0, 1, 1, 4, [(4, [0, 3, 1, 2])]⟩,
     ⟨3, 0o430000040100000310, 0, 1, 3, 2, [(2, [1, 3, 0, 2])]⟩,
     ⟨2, 0o100000010, 0, 0, 3, 3, [(2, [1, 0, 2]), (1, [1, 0, 2]), (0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
