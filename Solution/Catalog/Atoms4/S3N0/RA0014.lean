/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0014
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $14_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra14`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra14 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra14)⟩⟧ 0xf888876486728421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $14_{65}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra14Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [0x3000010000000000], [], [], [], [], [0x3000000000100000], [], [], [],
    [], [0x30000300000]],
   [[], [], [], [], [], [0x3000011001000000], [0x3000011000100000], [], [],
    [0x3000010001100000], [0x3000001001100000], [], [], [], [], [0x33003300000]],
   [[], [], [], [], [], [0x3000011001000000], [0x3000011000100000], [], [],
    [0x3000010001100000], [0x3000001001100000], [], [], [], [], [0x33003300000]],
   [[], [], [], [], [], [], [], [0x3330100000000000], [], [], [], [0x3330000010000000], [],
    [0x3100300030000000], [0x3010300030000000], [0x330300030000000]]]

/-- The algebra $14_{65}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra14 : Representable (ComplexAlgebra ra14) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3]
    (FastRef.words [0xf888876486728421])
    ra14Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S3N0
