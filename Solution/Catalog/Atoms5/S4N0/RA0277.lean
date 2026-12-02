/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0277
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $277_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra277`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra277 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra277)⟩⟧ 0x9818d0824c6418dff10c6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $277_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra277Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x100000100], [], [], [], [], [], [0x1000001000000, 0x400000000], [], [], [], [], [],
    [0x1000001000000, 0x400]],
   [[], [], [], [], [], [], [0x111101110000000, 0x1100011], [0x111101101000000, 0x1100011],
    [0x431104011000000, 0x1100011], [0x341100411000000, 0x1100011], [], [0x111001111000000,
    0x1100011], [0x110101111000000, 0x1100011], [0x401104311000000, 0x1100011],
    [0x41103411000000, 0x1100011], [], [0x111101111000000, 0x4400030], [0x111101111000000,
    0x4400003], [], [], [], [0x111101111000000, 0x3000044], [0x111101111000000, 0x300044], [],
    []],
   [[], [], [], [], [], [], [0x111101110000000, 0x1100011], [0x111101101000000, 0x1100011],
    [0x431104011000000, 0x1100011], [0x341100411000000, 0x1100011], [], [0x111001111000000,
    0x1100011], [0x110101111000000, 0x1100011], [0x401104311000000, 0x1100011],
    [0x41103411000000, 0x1100011], [], [0x111101111000000, 0x4400030], [0x111101111000000,
    0x4400003], [], [], [], [0x111101111000000, 0x3000044], [0x111101111000000, 0x300044], [],
    []],
   [[], [], [], [], [], [], [0x1100010000000, 0x100000100], [0x1100001000000, 0x100000100], [],
    [], [], [0x1000011000000, 0x100000100], [0x100011000000, 0x100000100], [], [], [], [], [],
    [0x1100011000000, 0x400000000], [], [], [], [], [], [0x1100011000000, 0x400]],
   [[], [], [], [], [], [], [0x1100010000000, 0x10001000], [0x1100001000000, 0x10001000], [],
    [], [], [0x1000011000000, 0x10001000], [0x100011000000, 0x10001000], [], [], [], [], [], [],
    [0x1100011000000, 0x40000000], [], [], [], [0x1100011000000, 0x4000], []]]

/-- The algebra $277_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra277 : Representable (ComplexAlgebra ra277) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xff10c6f7c5041041, 0x9818d0824c6418d])
    ra277Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
