/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2929
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2929_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2929`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2929 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2929)⟩⟧ 0xbb3bd0b3fdc43bdff13dcf545041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2929_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2929 : ¬Representable (ComplexAlgebra ra2929) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o144000010410000440100004110, 0, 1, 3, 4, []⟩,
     ⟨4, 0o143000010420000440100003210, 0, 1, 4, 4, []⟩,
     ⟨4, 0o144000010420000440100004210, 0, 1, 3, 4, []⟩,
     ⟨4, 0o143000010430000440100003310, 0, 1, 4, 4, []⟩,
     ⟨4, 0o343000030430000440100003310, 0, 1, 4, 4, []⟩,
     ⟨4, 0o324000030410000240100004110, 0, 1, 4, 4, [(4, [0, 1, 2, 4]), (2, [1, 0, 3, 4]),
      (0, [2, 0, 3, 4])]⟩,
     ⟨5, 0o134400010242000320210004420300042130, 0, 1, 4, 1, [(4, [5, 1, 3, 4]), (2, [5, 1, 3, 4]),
      (4, [2, 0, 5, 4]), (4, [5, 1, 3, 4]), (2, [5, 1, 3, 4]), (2, [2, 0, 4, 5]), (1, [2, 0, 4, 5]),
      (1, [2, 0, 4, 5]), (4, [1, 5, 2, 0])]⟩,
     ⟨5, 0o331400030342000330210001420300042130, 0, 1, 4, 4, [(2, [4, 1, 3, 5]), (3, [4, 1, 3, 5]),
      (5, [2, 0, 5, 4]), (2, [4, 1, 3, 5]), (2, [2, 0, 4, 5]), (3, [2, 0, 4, 5]),
      (2, [2, 0, 4, 5])]⟩,
     ⟨5, 0o142400010433000440210002320300043130, 0, 1, 4, 1, [(2, [2, 5, 0, 3]), (2, [2, 5, 0, 3]),
      (3, [1, 5, 0, 3]), (3, [1, 5, 0, 3]), (5, [2, 0, 5, 4]), (1, [5, 4, 1, 2, 0]),
      (0, [5, 2, 1, 3, 0]), (3, [1, 5, 0, 3])]⟩,
     ⟨4, 0o414000040410000140300004130, 0, 1, 3, 3, [(0, [0, 4, 2, 1, 3])]⟩,
     ⟨3, 0o430000040100000310, 0, 1, 4, 4, [(0, [0, 2, 1, 3])]⟩,
     ⟨2, 0o100000010, 0, 1, 3, 4, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
