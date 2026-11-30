/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0573
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $573_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra573`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra573 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra573)⟩⟧ 0xd949d091d5e44943f11def7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $573_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra573 : ¬Representable (ComplexAlgebra ra573) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o334200030241000320410004440100021110, 0, 1, 3, 4, []⟩,
     ⟨4, 0o241000020410000440100001110, 0, 1, 2, 4, [(0, [0, 1, 2, 3, 4])]⟩,
     ⟨4, 0o424000040420000240100004210, 0, 1, 1, 2, [(0, [4, 3, 0, 2])]⟩,
     ⟨4, 0o244000020440000440200004420, 0, 1, 1, 2, [(1, [4, 0, 2, 3])]⟩,
     ⟨3, 0o420000040400000240, 0, 1, 4, 2, [(1, [2, 3, 0, 1]), (0, [0, 2, 1, 3])]⟩,
     ⟨2, 0o200000020, 0, 1, 4, 4, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 2, 2, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
