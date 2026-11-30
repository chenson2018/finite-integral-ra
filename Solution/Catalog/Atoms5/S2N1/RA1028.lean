/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1028
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1028_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1028`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1028 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1028)⟩⟧ 0x1eee9d0efb5646b47f11d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1028_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1028 : ¬Representable (ComplexAlgebra ra1028) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o433400030322000440410004230100032110, 0, 1, 3, 2, []⟩,
     ⟨5, 0o433400030322000440310004240100032110, 0, 1, 3, 2, []⟩,
     ⟨5, 0o344300040422000330410003230100042110, 0, 1, 4, 2, []⟩,
     ⟨5, 0o344300040422000330310003240100042110, 0, 1, 4, 2, []⟩,
     ⟨5, 0o343400040142000310220004320100032210, 0, 1, 3, 2, [(3, [2, 3, 5, 0, 4]),
      (2, [2, 3, 5, 0, 4])]⟩,
     ⟨5, 0o434300030142000410220003320100042210, 0, 1, 4, 2, [(2, [2, 3, 5, 0, 4]),
      (1, [2, 3, 5, 0, 4])]⟩,
     ⟨4, 0o434000030220000420100003210, 0, 1, 2, 3, [(1, [2, 4, 0, 1, 3])]⟩,
     ⟨5, 0o121400010232000220310001440100032110, 0, 1, 3, 3, [(1, [2, 0, 3, 4, 5])]⟩,
     ⟨4, 0o412000030210000120200002120, 0, 1, 3, 4, [(0, [2, 4, 0, 1, 3]), (1, [0, 2, 1, 4]),
      (1, [0, 2, 1, 4])]⟩,
     ⟨3, 0o220000020100000210, 0, 1, 2, 3, [(0, [2, 0, 3, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 2, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
