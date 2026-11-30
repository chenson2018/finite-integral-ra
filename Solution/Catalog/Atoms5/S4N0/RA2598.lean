/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2598
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2598_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2598`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2598 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2598)⟩⟧ 0x737bd033fde47bdbe13dee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2598_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2598 : ¬Representable (ComplexAlgebra ra2598) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o411000040110000110300001130, 0, 1, 1, 2, []⟩,
     ⟨4, 0o421000040210000220300001130, 0, 1, 1, 1, []⟩,
     ⟨4, 0o422000040110000210300002130, 0, 1, 1, 2, []⟩,
     ⟨4, 0o412000040210000120300002130, 0, 1, 1, 1, []⟩,
     ⟨5, 0o214400020331000130310004330100041110, 0, 1, 1, 4, []⟩,
     ⟨5, 0o113300010332000130310003330100032110, 0, 1, 1, 4, []⟩,
     ⟨5, 0o114300010332000130310004330100032110, 0, 1, 1, 4, []⟩,
     ⟨5, 0o113400010332000130310003330100042110, 0, 1, 1, 4, []⟩,
     ⟨5, 0o114400010332000130310004330100042110, 0, 1, 1, 4, []⟩,
     ⟨5, 0o224400020332000230310004330100042110, 0, 1, 1, 4, []⟩,
     ⟨5, 0o133200010133000310310003330200023120, 0, 1, 1, 4, []⟩,
     ⟨5, 0o213300020331000130310003330300031130, 0, 1, 1, 4, []⟩,
     ⟨5, 0o133200010143000310310003430200023120, 0, 1, 1, 4, []⟩,
     ⟨5, 0o133200010134000310310003330200024120, 0, 1, 1, 4, []⟩,
     ⟨5, 0o133200010144000310310003430200024120, 0, 1, 1, 4, []⟩,
     ⟨4, 0o331000030310000330100001110, 0, 1, 4, 4, [(14, [2, 3, 0, 4]), (10, [0, 1, 2, 3, 4]),
      (10, [0, 1, 3, 2, 4]), (12, [2, 3, 0, 4])]⟩,
     ⟨4, 0o332000030310000330100002110, 0, 1, 4, 4, [(7, [0, 1, 2, 3, 4]), (14, [2, 3, 0, 4]),
      (12, [2, 3, 0, 4]), (6, [0, 1, 2, 3, 4])]⟩,
     ⟨4, 0o333000030110000310300003130, 0, 1, 1, 2, [(11, [4, 3, 0, 1, 2]), (6, [4, 3, 0, 2, 1]),
      (5, [2, 3, 0, 1, 4]), (9, [4, 3, 0, 1, 2]), (3, [4, 3, 0, 2, 1])]⟩,
     ⟨4, 0o433000040110000310300003130, 0, 1, 1, 2, [(11, [4, 3, 0, 1, 2]), (5, [4, 3, 0, 2, 1]),
      (9, [4, 3, 0, 1, 2]), (3, [4, 3, 0, 2, 1])]⟩,
     ⟨3, 0o110000010300000130, 0, 1, 3, 3, [(3, [2, 0, 1, 3]), (2, [2, 0, 1, 3]),
      (1, [0, 1, 2, 3]), (0, [0, 1, 2, 3])]⟩,
     ⟨2, 0o100000010, 0, 1, 1, 3, [(0, [1, 2, 0])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
