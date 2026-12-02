/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0088
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $88_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra88`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra88 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra88)⟩⟧ 0x1f8421080444440477120471c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $88_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra88Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x400000200], [], [], [], [], [], [0x1000000,
    0x400000100], [], [], [], [], [], [0x1000002000000, 0x400000000], [], [], [], [], [],
    [0x4000004000000, 0x400]],
   [[], [], [], [], [], [], [0x21200010000000, 0x400000020], [0x12100001000000, 0x400000020],
    [], [], [], [0x22000011000000, 0x400000010], [0x10200011000000, 0x400000010],
    [0x1200012000000, 0x400000010], [], [], [], [0x11100022000000, 0x400000000], [], [], [], [],
    [], [], [0x44400044000000, 0x40]],
   [[], [], [], [], [], [], [0x1200210000000, 0x400000002], [0x2100101000000, 0x400000002],
    [0x1200012000000, 0x400000002], [], [], [0x2000211000000, 0x400000001], [0x200111000000,
    0x400000001], [], [], [], [0x1100222000000, 0x400000000], [], [], [], [], [], [], [],
    [0x4400444000000, 0x4]],
   [[], [], [], [], [], [], [], [0x100000000000, 0x400000000], [], [], [], [0x10000000,
    0x400000000], [], [], [], [], [], [], [], [], [], [], [], [], [0x400040000000]],
   [[], [], [], [], [], [], [], [], [], [0x100000000000000, 0x444402000], [], [], [], [],
    [0x1000000000, 0x444401000], [], [], [], [], [0x100002000000000, 0x444400000], [],
    [0x400004000000000, 0x421004000], [0x400004000000000, 0x410104000], [0x400004000000000,
    0x401204000], [0x400004000000000, 0x44404000]]]

/-- The algebra $88_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra88 : Representable (ComplexAlgebra ra88) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x77120471c5041041, 0x1f84210804444404])
    ra88Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
