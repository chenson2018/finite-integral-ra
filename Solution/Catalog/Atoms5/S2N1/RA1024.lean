/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1024
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1024_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1024`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1024 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1024)⟩⟧ 0x16ee9d0ebb5646b47f11d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1024_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1024 : ¬Representable (ComplexAlgebra ra1024) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o433400030322000440410004230100032110, 0, 1, 3, 2, []⟩,
     ⟨5, 0o433400030322000440310004240100032110, 0, 1, 3, 2, []⟩,
     ⟨5, 0o333400040434000430220004420100033210, 0, 1, 2, 3, []⟩,
     ⟨5, 0o333400040441000430210004320200031120, 0, 1, 3, 4, [(0, [0, 2, 1, 5, 4]),
      (2, [0, 2, 3, 1, 5]), (2, [0, 2, 3, 1, 5])]⟩,
     ⟨5, 0o343400040142000310220004320100032210, 0, 1, 3, 2, [(3, [2, 3, 5, 0, 4]),
      (2, [2, 3, 5, 0, 4])]⟩,
     ⟨4, 0o232000020310000440100002110, 0, 1, 3, 3, [(4, [0, 2, 1, 3, 4]), (1, [0, 3, 2, 1, 4])]⟩,
     ⟨4, 0o434000030220000420100003210, 0, 1, 2, 3, [(1, [2, 4, 0, 1, 3])]⟩,
     ⟨3, 0o210000020200000120, 0, 1, 3, 4, [(1, [2, 3, 0, 1]), (0, [0, 2, 1, 3])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 2, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
