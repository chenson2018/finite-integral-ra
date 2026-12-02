/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0020
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $20_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra20`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra20 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra20)⟩⟧ 0xf8a88524a2f28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $20_{65}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra20Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [0x1000010000000000], [], [], [], [], [0x3000000000100000], [], [], [],
    [], [0x30000100000]],
   [[], [], [], [], [], [0x1010001011000000], [0x3010001030100000], [0x1010001003100000], [],
    [0x3030000011100000], [], [], [], [0x1000003011100000], [], [0x10003013100000]],
   [[], [], [], [], [], [0x1000010000000000], [], [], [], [], [0x3000000000100000], [], [], [],
    [], [0x30000100000]],
   [[], [], [], [], [], [0x1110100010000000], [], [0x1310100000100000], [], [], [],
    [0x3330000010100000], [], [0x1100300010100000], [0x3010300030100000], [0x310300010100000]]]

/-- The algebra $20_{65}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra20 : Representable (ComplexAlgebra ra20) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3]
    (FastRef.words [0xf8a88524a2f28421])
    ra20Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S3N0
