/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0288
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $288_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra288`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra288 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra288)⟩⟧ 0x1f85ad08244645851c12c6c645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $288_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra288Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x4000000000000, 0x400000100], [], [], [], [], [], [0x4000000,
    0x400000100], [], [], [], [], [], [0x1000001000000, 0x400000000], [], [], [], [], [],
    [0x1000001000000, 0x400]],
   [[], [], [], [], [], [], [], [], [0x430004000000000, 0x401100011], [0x440000400000000,
    0x401100011], [], [], [], [0x400004300000000, 0x401100011], [0x40004400000000, 0x401100011],
    [], [0x110001100000000, 0x404400030], [0x110001100000000, 0x404400003], [], [], [],
    [0x110001100000000, 0x404000044], [0x110001100000000, 0x400400044], [], [0x140001400000000,
    0x4400044]],
   [[], [], [], [], [], [], [], [], [0x400004000000000, 0x401100001], [0x400000400000000,
    0x401100001], [], [], [], [], [0x4400000000, 0x401100001], [], [0x100001100000000,
    0x404400000], [], [], [], [], [0x100001100000000, 0x404000004], [0x100001100000000,
    0x400400004], [], [0x100001400000000, 0x4400004]],
   [[], [], [], [], [], [], [0x400040000000, 0x400000100], [0x400004000000, 0x400000100], [],
    [], [], [0x44000000, 0x400000100], [], [], [], [], [], [], [0x100011000000, 0x400000000],
    [], [], [], [], [], [0x100011000000, 0x400]],
   [[], [], [], [], [], [], [0x404404040000000, 0x414401000], [0x404404004000000, 0x414401000],
    [], [0x404400044000000, 0x441101000], [], [0x404004044000000, 0x414401000],
    [0x400404044000000, 0x414401000], [], [0x4404044000000, 0x441101000], [], [], [], [],
    [0x101101011000000, 0x444400000], [], [0x104401044000000, 0x414004000], [0x104401044000000,
    0x410404000], [0x401104011000000, 0x401104000], [0x101101011000000, 0x44404000]]]

/-- The algebra $288_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra288 : Representable (ComplexAlgebra ra288) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x1c12c6c645041041, 0x1f85ad0824464585])
    ra288Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
