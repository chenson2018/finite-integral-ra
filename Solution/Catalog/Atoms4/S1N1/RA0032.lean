/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0032
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $32_{37}$ is not representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra32`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra32 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra32)⟩⟧ 0xafe8f6e4eed28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $32_{37}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra32 : ¬Representable (ComplexAlgebra ra32) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o123000010230000330100002210, 0, 1, 3, 3, []⟩,
     ⟨5, 0o121300010123000310210001330100022110, 0, 1, 3, 3, []⟩,
     ⟨5, 0o231300030321000220110001310300021120, 0, 1, 3, 1, [(0, [2, 1, 0, 3, 5]),
      (1, [5, 1, 0, 3]), (0, [5, 1, 3, 0, 2]), (1, [5, 1, 0, 3])]⟩,
     ⟨5, 0o121300010321000320110001310300021120, 0, 1, 1, 3, [(1, [0, 5, 2, 1, 4]),
      (2, [0, 5, 1, 4])]⟩,
     ⟨5, 0o221300030321000320110001310300021120, 0, 1, 1, 3, [(2, [0, 5, 2, 1, 4]),
      (3, [0, 5, 1, 4])]⟩,
     ⟨5, 0o221300030311000320210001130300021120, 0, 1, 1, 3, [(3, [0, 5, 3, 1, 4]),
      (4, [0, 5, 1, 4]), (3, [0, 3, 5, 4, 1]), (4, [0, 5, 1, 4])]⟩,
     ⟨4, 0o213000030210000130300002120, 0, 1, 1, 1, [(0, [0, 1, 2, 4, 3]), (1, [0, 1, 4, 2, 3]),
      (3, [0, 1, 4, 2, 3])]⟩,
     ⟨5, 0o131300010321000220110001310300021120, 0, 1, 3, 1, [(5, [2, 1, 0, 3, 5]),
      (1, [3, 1, 0, 4, 5]), (6, [5, 1, 0, 3]), (5, [5, 1, 3, 0, 2]), (6, [5, 1, 0, 3])]⟩,
     ⟨4, 0o321000020110000310300001120, 0, 1, 3, 1, [(6, [2, 1, 0, 3, 4]), (1, [3, 1, 0, 4]),
      (7, [4, 1, 0, 3]), (6, [4, 1, 3, 0, 2]), (7, [4, 1, 0, 3])]⟩,
     ⟨4, 0o311000020210000130300001120, 0, 1, 3, 1, [(5, [2, 1, 4, 0, 3]), (1, [2, 1, 4, 0, 3]),
      (2, [2, 1, 0, 4]), (2, [2, 1, 0, 4]), (8, [4, 1, 0, 2])]⟩,
     ⟨4, 0o311000020310000120300001120, 0, 1, 2, 1, [(6, [0, 4, 2, 3, 1]), (8, [0, 3, 2, 4, 1]),
      (3, [0, 4, 2, 1]), (3, [0, 4, 2, 1]), (9, [0, 2, 1, 4])]⟩,
     ⟨3, 0o110000010300000120, 0, 1, 1, 2, [(2, [0, 1, 2, 3]), (1, [0, 1, 3, 2])]⟩,
     ⟨3, 0o210000030300000120, 0, 1, 1, 1, [(2, [0, 1, 2, 3]), (3, [0, 1, 3, 2])]⟩,
     ⟨3, 0o310000020300000120, 0, 1, 1, 1, [(2, [0, 1, 2, 3]), (4, [3, 2, 0, 1])]⟩,
     ⟨2, 0o100000010, 0, 0, 2, 3, [(2, [0, 2, 1]), (1, [0, 2, 1]), (0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S1N1
