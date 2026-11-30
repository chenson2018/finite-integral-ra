/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1713
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1713_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1713`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1713 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1713)⟩⟧ 0x1f95bd093dde459dbf13def745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1713_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1713 : ¬Representable (ComplexAlgebra ra1713) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o143000010420000440100003210, 0, 1, 3, 3, []⟩,
     ⟨4, 0o142000010420000440200002220, 0, 1, 3, 3, []⟩,
     ⟨4, 0o143000010430000440100003310, 0, 1, 2, 3, []⟩,
     ⟨5, 0o311300030141000110420001440200031220, 0, 1, 3, 3, []⟩,
     ⟨4, 0o424000040210000220100004110, 0, 1, 3, 3, [(0, [1, 3, 2, 0, 4]), (3, [4, 3, 2, 0]),
      (1, [4, 3, 0, 2])]⟩,
     ⟨4, 0o143000010430000440400003340, 0, 1, 2, 2, [(0, [2, 4, 3, 1]), (0, [3, 4, 2, 1]),
      (3, [4, 1, 2, 3])]⟩,
     ⟨3, 0o330000030100000310, 0, 1, 4, 4, [(3, [2, 3, 0, 1]), (0, [2, 3, 0, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 3, 3, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
