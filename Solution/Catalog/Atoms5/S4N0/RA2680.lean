/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2680
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2680_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2680`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2680 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2680)⟩⟧ 0x1db69d0b3f5e46b43e11dee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2680_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2680 : ¬Representable (ComplexAlgebra ra2680) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o324300030422000240310004230100032110, 0, 1, 2, 4, []⟩,
     ⟨5, 0o424300040422000240310004230100032110, 0, 1, 2, 4, []⟩,
     ⟨5, 0o123400010243000220410003440200043120, 0, 1, 4, 4, []⟩,
     ⟨5, 0o241300020344000430210001420300034130, 0, 1, 4, 2, []⟩,
     ⟨5, 0o244300020134000410320004330400034240, 0, 1, 4, 4, []⟩,
     ⟨5, 0o321400030442000240410001440300042130, 0, 1, 4, 4, []⟩,
     ⟨5, 0o444300040432000440210004320400032140, 0, 1, 2, 4, []⟩,
     ⟨4, 0o234000020410000340200004120, 0, 1, 3, 4, [(4, [0, 1, 2, 4, 3]), (3, [4, 2, 3, 1, 0]),
      (2, [1, 4, 0, 2, 3]), (1, [0, 4, 2, 1, 3]), (0, [0, 3, 2, 1, 4])]⟩,
     ⟨4, 0o423000040320000230400003240, 0, 1, 1, 2, [(7, [4, 3, 0, 1, 2])]⟩,
     ⟨4, 0o424000040420000240300004230, 0, 1, 1, 1, [(7, [4, 0, 1, 2, 3]), (7, [4, 1, 0, 3, 2])]⟩,
     ⟨3, 0o420000040300000230, 0, 1, 4, 2, [(2, [2, 0, 3, 1]), (1, [0, 3, 2, 1]),
      (0, [0, 1, 2, 3])]⟩,
     ⟨2, 0o200000020, 0, 1, 3, 4, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 2, 2, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
