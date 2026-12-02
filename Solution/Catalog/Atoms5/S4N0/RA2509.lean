/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2509
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $2509_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2509`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2509 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2509)⟩⟧ 0x11339d0326d643adff11d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $2509_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra2509Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x100000100], [], [], [], [], [], [0x1000001000000, 0x100000000], [], [], [], [], [],
    [0x1000001000000, 0x100]],
   [[], [], [], [], [], [], [0x111101110000000, 0x11101011], [0x111101101000000, 0x11101011],
    [0x131101011000000, 0x31101011], [0x411100111000000, 0x11104011], [], [0x111001111000000,
    0x11101011], [0x110101111000000, 0x11101011], [0x101101311000000, 0x31101011],
    [0x11104111000000, 0x11104011], [], [0x111101111000000, 0x11103030], [0x111101111000000,
    0x11103003], [], [0x411104111000000, 0x11100033], [], [0x111101111000000, 0x44001011],
    [0x111101111000000, 0x40401011], [0x131101311000000, 0x4401011], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x11101011], [0x111101101000000, 0x11101011],
    [0x131101011000000, 0x31101011], [0x411100111000000, 0x11104011], [], [0x111001111000000,
    0x11101011], [0x110101111000000, 0x11101011], [0x101101311000000, 0x31101011],
    [0x11104111000000, 0x11104011], [], [0x111101111000000, 0x11103030], [0x111101111000000,
    0x11103003], [], [0x411104111000000, 0x11100033], [], [0x111101111000000, 0x44001011],
    [0x111101111000000, 0x40401011], [0x131101311000000, 0x4401011], []],
   [[], [], [], [], [], [], [0x101101010000000, 0x1100100], [0x101101001000000, 0x1100100], [],
    [0x401100011000000, 0x1100100], [], [0x101001011000000, 0x1100100], [0x100101011000000,
    0x1100100], [], [0x1104011000000, 0x1100100], [], [], [], [0x101101011000000, 0x1100000],
    [], [], [0x101101011000000, 0x4000100], [0x101101011000000, 0x400100], [], []],
   [[], [], [], [], [], [], [0x11100110000000, 0x100000011], [0x11100101000000, 0x100000011],
    [0x31100011000000, 0x100000011], [], [], [0x11000111000000, 0x100000011], [0x10100111000000,
    0x100000011], [0x1100311000000, 0x100000011], [], [], [0x11100111000000, 0x100000030],
    [0x11100111000000, 0x100000003], [], [], [], [], [], [], [0x11100111000000, 0x11]]]

/-- The algebra $2509_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra2509 : Representable (ComplexAlgebra ra2509) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xff11d6f7c5041041, 0x11339d0326d643ad])
    ra2509Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
