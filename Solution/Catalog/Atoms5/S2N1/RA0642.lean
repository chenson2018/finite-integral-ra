/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0642
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $642_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra642`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra642 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra642)⟩⟧ 0x1add9d0ee8de419dff13d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $642_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra642 : ¬Representable (ComplexAlgebra ra642) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o134300010432000430310003440100042110, 0, 1, 4, 3, []⟩,
     ⟨5, 0o443400030432000330420004430100032210, 0, 1, 4, 3, []⟩,
     ⟨4, 0o443000030340000340100004310, 0, 1, 3, 2, [(1, [4, 3, 2, 1, 0])]⟩,
     ⟨4, 0o344000040330000340400003430, 0, 1, 2, 3, [(1, [4, 3, 2, 0, 1])]⟩,
     ⟨3, 0o340000040400000330, 0, 1, 4, 4, [(1, [3, 2, 0, 1]), (0, [2, 1, 0, 3]),
      (0, [0, 2, 3, 1])]⟩,
     ⟨2, 0o400000030, 0, 1, 3, 3, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 3, 4, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
