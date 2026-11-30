/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2989
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2989_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2989`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2989 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2989)⟩⟧ 0xfb7bd0b1fde47bdfe13dee645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2989_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2989 : ¬Representable (ComplexAlgebra ra2989) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨5, 0o443100040321000430110003210300011130, 0, 1, 1, 4, []⟩,
     ⟨5, 0o443100040321000430110003210400011140, 0, 1, 1, 4, []⟩,
     ⟨4, 0o321000030110000210300001130, 0, 1, 1, 3, [(1, [0, 1, 2, 3, 4])]⟩,
     ⟨4, 0o321000030110000210400001140, 0, 1, 1, 3, [(1, [0, 1, 2, 3, 4])]⟩,
     ⟨3, 0o110000010300000130, 0, 1, 1, 2, [(1, [2, 3, 0, 1]), (0, [2, 3, 0, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 1, 3, [(0, [1, 2, 0])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
