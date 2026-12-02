/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0162
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $162_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra162`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra162 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra162)⟩⟧ 0x1f8421081dce441cb7120e73c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $162_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra162Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x400000100], [], [], [], [], [], [0x1000000,
    0x400000100], [], [], [], [], [], [0x1000001000000, 0x400000000], [], [], [], [], [],
    [0x4000004000000, 0x400]],
   [[], [], [], [], [], [], [0x11100110000000, 0x400000111], [0x11100101000000, 0x400000111],
    [0x11100011000000, 0x400000111], [], [], [0x11000111000000, 0x400000111], [0x10100111000000,
    0x400000111], [0x1100111000000, 0x400000111], [], [], [0x11100111000000, 0x400000110],
    [0x11100111000000, 0x400000101], [0x11100111000000, 0x400000011], [], [], [], [], [],
    [0x44400444000000, 0x444]],
   [[], [], [], [], [], [], [0x10100110000000, 0x400000111], [0x10100101000000, 0x400000111],
    [0x10100011000000, 0x400000111], [], [], [0x10000111000000, 0x400000111], [],
    [0x100111000000, 0x400000111], [], [], [0x10100111000000, 0x400000110], [0x10100111000000,
    0x400000101], [0x10100111000000, 0x400000011], [], [], [], [], [], [0x40400444000000,
    0x444]],
   [[], [], [], [], [], [], [0x11100110000000, 0x400000011], [0x11100101000000, 0x400000011],
    [0x11100011000000, 0x400000011], [], [], [0x11000111000000, 0x400000011], [0x10100111000000,
    0x400000011], [0x1100111000000, 0x400000011], [], [], [0x11100111000000, 0x400000010],
    [0x11100111000000, 0x400000001], [], [], [], [], [], [], [0x44400444000000, 0x44]],
   [[], [], [], [], [], [], [], [], [], [0x100000000000000, 0x444401000], [], [], [], [],
    [0x1000000000, 0x444401000], [], [], [], [], [0x100001000000000, 0x444400000], [],
    [0x400004000000000, 0x411004000], [0x400004000000000, 0x410104000], [0x400004000000000,
    0x401104000], [0x400004000000000, 0x44404000]]]

/-- The algebra $162_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra162 : Representable (ComplexAlgebra ra162) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xb7120e73c5041041, 0x1f8421081dce441c])
    ra162Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
