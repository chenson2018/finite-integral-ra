/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0665
public import Solution.Theory.Distinct
public import Solution.Theory.Refutation

/-!
# The integral relation algebra $665_{1316}$ is not representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra665`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra665 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra665)⟩⟧ 0x1addbd0fe8de419dff13def745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The algebra $665_{1316}$ is not representable: the list is a refutation by lemmas. -/
theorem not_representable_ra665 : ¬Representable (ComplexAlgebra ra665) :=
  IntegralAtom.not_representable_of_lemmas
    [⟨4, 0o142000010420000330100002210, 0, 1, 4, 3, []⟩,
     ⟨4, 0o132000010420000430100002210, 0, 1, 4, 4, []⟩,
     ⟨4, 0o132000010320000440400002230, 0, 1, 4, 4, []⟩,
     ⟨5, 0o411200030141000110320001340400021230, 0, 1, 4, 4, []⟩,
     ⟨4, 0o232000020310000440100002110, 0, 1, 4, 4, [(0, [3, 1, 2, 4, 0]), (2, [3, 4, 0, 2]),
      (3, [3, 4, 0, 2])]⟩,
     ⟨4, 0o142000010320000340200002220, 0, 1, 3, 4, [(0, [2, 4, 3, 0]), (0, [3, 4, 2, 0]),
      (2, [0, 4, 2, 3])]⟩,
     ⟨3, 0o220000020100000210, 0, 1, 3, 3, [(4, [2, 3, 1, 0]), (0, [2, 3, 0, 1])]⟩,
     ⟨2, 0o100000010, 0, 1, 2, 2, [(0, [0, 1, 2])]⟩,
     ⟨1, 0o0, 0, 0, 1, 1, [(0, [0, 1])]⟩]
    (by decide +kernel)

end RACatalog.S2N1
