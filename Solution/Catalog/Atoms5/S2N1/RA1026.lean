/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1026
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $1026_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1026`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1026 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1026)⟩⟧ 0x1eee9d0efb5646b43f11d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $1026_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra1026 : ¬Representable (ComplexAlgebra ra1026) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o343400040142000310220004320100032210, 0, 1, 2, 3, []⟩,
     ⟨4, 0o434000030220000420100003210, 0, 1, 2, 3, [(0, [2, 4, 0, 1, 3])]⟩,
     ⟨3, 0o420000030400000230, 0, 1, 2, 3, [(0, [3, 2, 0, 1])]⟩,
     ⟨2, 0o200000020, 0, 1, 3, 3, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 2, 2, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
