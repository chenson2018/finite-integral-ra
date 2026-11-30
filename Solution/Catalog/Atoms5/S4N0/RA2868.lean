/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2868
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $2868_{3013}$ is not representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2868`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2868 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2868)⟩⟧ 0x1fb6bd0b37d646bcff13d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $2868_{3013}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra2868 : ¬Representable (ComplexAlgebra ra2868) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o413000040310000130200003120, 0, 1, 3, 3, []⟩,
     ⟨4, 0o443000040310000430200003120, 0, 1, 3, 3, []⟩,
     ⟨4, 0o434000040430000340200004320, 0, 1, 3, 3, []⟩,
     ⟨5, 0o322300030322000230210002220100032110, 0, 1, 3, 4, []⟩,
     ⟨5, 0o324300030342000230410004440100032110, 0, 1, 3, 2, []⟩,
     ⟨5, 0o322300030322000230210002220200032120, 0, 1, 3, 4, []⟩,
     ⟨5, 0o234300020143000310420004440100033210, 0, 1, 3, 2, []⟩,
     ⟨5, 0o324300030342000230410004440400032140, 0, 1, 3, 2, []⟩,
     ⟨4, 0o444000040310000430200004120, 0, 1, 3, 3, [(1, [4, 3, 2, 0, 1]), (0, [0, 3, 2, 1, 4])]⟩,
     ⟨4, 0o444000040330000430200004320, 0, 1, 1, 3, [(4, [4, 3, 0, 2, 1]), (1, [0, 3, 4, 1, 2])]⟩,
     ⟨5, 0o323400030124000210310003230100044110, 0, 1, 3, 2, [(9, [1, 5, 0, 4]), (8, [5, 4, 3, 0]),
      (8, [1, 5, 0, 4]), (8, [5, 3, 4, 0]), (6, [2, 5, 3, 4, 1]), (7, [3, 5, 4, 0]),
      (9, [1, 5, 0, 4]), (8, [5, 4, 3, 0]), (8, [5, 3, 4, 0]), (4, [2, 5, 3, 4, 1]),
      (9, [1, 5, 0, 4]), (8, [1, 5, 0, 4]), (8, [5, 3, 4, 0]), (7, [3, 5, 4, 0])]⟩,
     ⟨4, 0o332000030210000320300002130, 0, 1, 4, 4, [(0, [4, 3, 2, 0, 1]), (1, [0, 3, 1, 4]),
      (2, [2, 1, 0, 4]), (2, [0, 3, 2, 4])]⟩,
     ⟨3, 0o310000030200000120, 0, 1, 3, 3, [(0, [0, 3, 2, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 3, [(0, [0, 2, 1])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S4N0
