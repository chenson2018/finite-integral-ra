/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0768
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $768_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra768`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra768 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra768)⟩⟧ 0xa3dbd03c9de459ddd13ded7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $768_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra768 : ¬Representable (ComplexAlgebra ra768) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o342100040112000310210002120400012130, 0, 1, 2, 2, []⟩,
     ⟨5, 0o431200030421000430210001220400021130, 0, 1, 2, 2, []⟩,
     ⟨5, 0o331200040142000410210001320300022140, 0, 1, 2, 2, []⟩,
     ⟨5, 0o142300010233000320210002420100044110, 0, 1, 3, 2, []⟩,
     ⟨5, 0o232200020144000410220002320200023220, 0, 1, 2, 3, []⟩,
     ⟨4, 0o224000020320000240100003210, 0, 1, 3, 4, [(1, [4, 3, 2, 0, 1])]⟩,
     ⟨5, 0o123300010332000240110004410100042110, 0, 1, 2, 4, [(5, [4, 0, 5, 2, 3]),
      (4, [4, 0, 5, 3, 2])]⟩,
     ⟨5, 0o343200040124000310420004230200023220, 0, 1, 2, 2, [(2, [0, 5, 2, 3, 1]),
      (2, [1, 5, 3, 2, 0])]⟩,
     ⟨4, 0o124000010420000230100003210, 0, 1, 3, 4, [(1, [2, 4, 3, 0, 1]), (5, [3, 0, 2, 4, 1]),
      (5, [2, 1, 3, 4, 0])]⟩,
     ⟨4, 0o223000020410000230200004120, 0, 1, 3, 2, [(3, [4, 2, 1, 3]), (3, [0, 2, 1, 4]),
      (1, [1, 3, 0, 2, 4])]⟩,
     ⟨3, 0o320000040100000210, 0, 1, 4, 2, [(1, [2, 3, 0, 1]), (0, [0, 2, 1, 3])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 3, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
