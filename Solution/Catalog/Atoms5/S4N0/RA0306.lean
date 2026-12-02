/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0306
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $306_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra306`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra306 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra306)⟩⟧ 0x1f85ad0824c6458dff12c6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $306_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra306Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x100000100], [], [], [], [], [], [0x1000001000000, 0x400000000], [], [], [], [], [],
    [0x1000001000000, 0x400]],
   [[], [], [], [], [], [], [0x111101110000000, 0x101100011], [0x111101101000000, 0x101100011],
    [0x431104011000000, 0x401100011], [0x141100411000000, 0x101100011], [], [0x111001111000000,
    0x101100011], [0x110101111000000, 0x101100011], [0x401104311000000, 0x401100011],
    [0x41101411000000, 0x101100011], [], [0x111101111000000, 0x404400030], [0x111101111000000,
    0x404400003], [], [], [], [0x111101111000000, 0x101000044], [0x111101111000000,
    0x100100044], [], [0x141101411000000, 0x1100044]],
   [[], [], [], [], [], [], [0x111101110000000, 0x101100011], [0x111101101000000, 0x101100011],
    [0x431104011000000, 0x401100011], [0x141100411000000, 0x101100011], [], [0x111001111000000,
    0x101100011], [0x110101111000000, 0x101100011], [0x401104311000000, 0x401100011],
    [0x41101411000000, 0x101100011], [], [0x111101111000000, 0x404400030], [0x111101111000000,
    0x404400003], [], [], [], [0x111101111000000, 0x101000044], [0x111101111000000,
    0x100100044], [], [0x141101411000000, 0x1100044]],
   [[], [], [], [], [], [], [0x1100010000000, 0x100000100], [0x1100001000000, 0x100000100], [],
    [], [], [0x1000011000000, 0x100000100], [0x100011000000, 0x100000100], [], [], [], [], [],
    [0x1100011000000, 0x400000000], [], [], [], [], [], [0x1100011000000, 0x400]],
   [[], [], [], [], [], [], [0x101101010000000, 0x111101000], [0x101101001000000, 0x111101000],
    [], [0x101100011000000, 0x141101000], [], [0x101001011000000, 0x111101000],
    [0x100101011000000, 0x111101000], [], [0x1101011000000, 0x141101000], [], [], [], [],
    [0x101101011000000, 0x444400000], [], [0x101101011000000, 0x111004000], [0x101101011000000,
    0x110104000], [0x401104011000000, 0x401104000], [0x101101011000000, 0x41104000]]]

/-- The algebra $306_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra306 : Representable (ComplexAlgebra ra306) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xff12c6f7c5041041, 0x1f85ad0824c6458d])
    ra306Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
