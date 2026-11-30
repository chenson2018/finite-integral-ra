/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1709
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1709_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1709`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1709 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1709)⟩⟧ 0x1f95bd091dde459dbf13def745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1709_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1709 : ¬Representable (ComplexAlgebra ra1709) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o133000010320000330100003210, 0, 1, 3, 4, []⟩,
     ⟨5, 0o113300010313000130310003130100033110, 0, 1, 2, 4, []⟩,
     ⟨5, 0o132300010133000310310002330200033120, 0, 1, 2, 4, []⟩,
     ⟨5, 0o312300030132000110330002330200032320, 0, 1, 2, 4, []⟩,
     ⟨4, 0o313000030310000130100003110, 0, 1, 3, 3, [(2, [0, 1, 2, 3, 4]), (3, [3, 1, 4, 2]),
      (3, [2, 0, 4, 3]), (1, [2, 4, 0, 1, 3])]⟩,
     ⟨4, 0o323000030310000230100003110, 0, 1, 3, 3, [(4, [1, 0, 3, 4]), (2, [1, 3, 0, 2, 4]),
      (4, [1, 0, 3, 4]), (1, [3, 4, 0, 1, 2])]⟩,
     ⟨3, 0o310000030100000110, 0, 1, 3, 3, [(1, [0, 2, 1, 3]), (0, [0, 2, 1, 3])]⟩,
     ⟨2, 0o100000010, 0, 1, 1, 3, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
