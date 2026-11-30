/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1877
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1877_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1877`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1877 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1877)⟩⟧ 0xdd59d0d5dde459dbf11def745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1877_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1877 : ¬Representable (ComplexAlgebra ra1877) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o224000020420000240200004220, 0, 1, 4, 4, []⟩,
     ⟨4, 0o244000020440000440200004420, 0, 1, 2, 4, []⟩,
     ⟨4, 0o334000030430000340300004330, 0, 1, 4, 4, []⟩,
     ⟨4, 0o344000030440000440300004430, 0, 1, 3, 4, []⟩,
     ⟨5, 0o423100040231000220310003330100011110, 0, 1, 1, 4, [(1, [3, 1, 5, 4])]⟩,
     ⟨5, 0o324100030241000220410004440100011110, 0, 1, 1, 3, [(1, [3, 4, 1, 5])]⟩,
     ⟨5, 0o334100030241000320410004440100011110, 0, 1, 1, 2, [(4, [2, 3, 1, 5])]⟩,
     ⟨5, 0o223100020421000240210003220100011110, 0, 1, 1, 4, [(6, [1, 2, 3, 5]), (6, [1, 2, 3, 5]),
      (1, [0, 5, 3, 1, 4]), (1, [0, 5, 2, 1, 4])]⟩,
     ⟨5, 0o443100040231000420310003330100011110, 0, 1, 1, 4, [(5, [2, 1, 5, 4]),
      (1, [0, 4, 2, 3, 5]), (1, [0, 5, 2, 3, 1])]⟩,
     ⟨4, 0o321000030210000220100001110, 0, 1, 1, 4, [(1, [0, 2, 1, 4, 3]), (3, [0, 4, 1, 2, 3])]⟩,
     ⟨4, 0o331000030210000320100001110, 0, 1, 1, 4, [(5, [0, 3, 2, 1, 4]), (1, [0, 3, 1, 2, 4]),
      (3, [0, 4, 1, 2, 3])]⟩,
     ⟨3, 0o210000020100000110, 0, 1, 1, 3, [(1, [0, 2, 1, 3]), (0, [0, 1, 2, 3])]⟩,
     ⟨2, 0o100000010, 0, 1, 1, 2, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
