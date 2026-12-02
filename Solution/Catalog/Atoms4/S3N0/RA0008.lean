/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0008
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $8_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra8`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra8 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra8)⟩⟧ 0xf888874484328421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $8_{65}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra8Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [0x3000020000000000], [], [], [], [], [0x3000000000200000], [], [], [],
    [], [0x30000300000]],
   [[], [], [], [], [], [0x3000020000000000], [], [], [], [], [0x3000000000200000], [], [], [],
    [], [0x30000300000]],
   [[], [], [], [], [], [], [0x3000022000000000], [], [], [0x3000020002000000],
    [0x3000002002000000], [], [], [], [], [0x33003000000]],
   [[], [], [], [], [], [], [], [0x3330200000000000], [], [], [], [0x3330000020000000], [],
    [0x3200300030000000], [0x3020300030000000], [0x330300030000000]]]

/-- The algebra $8_{65}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra8 : Representable (ComplexAlgebra ra8) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3]
    (FastRef.words [0xf888874484328421])
    ra8Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S3N0
