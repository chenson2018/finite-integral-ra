/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0030
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $30_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra30`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra30 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra30)⟩⟧ 0x926823e46ef28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $30_{65}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra30Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [0x1000010000000000], [], [], [], [], [0x1000000000100000], [], [], [],
    [], [0x10000100000]],
   [[], [], [], [], [], [0x110111011000000], [0x110111010100000], [0x110311001100000], [],
    [0x110110011100000], [0x110101011100000], [0x110011031100000], [], [0x300111011100000],
    [0x30111011100000], []],
   [[], [], [], [], [], [0x10001011000000], [0x10001010100000], [0x10001001100000], [],
    [0x10000011100000], [], [], [], [0x1011100000], [], []],
   [[], [], [], [], [], [0x1000001001000000], [0x1000001000100000], [], [],
    [0x1000000001100000], [], [], [], [], [], [0x1001100000]]]

/-- The algebra $30_{65}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra30 : Representable (ComplexAlgebra ra30) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3]
    (FastRef.words [0x926823e46ef28421])
    ra30Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S3N0
