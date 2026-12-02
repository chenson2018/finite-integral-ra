/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2348
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $2348_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2348`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2348 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2348)⟩⟧ 0x1736bd0326d646acff13d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $2348_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra2348Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x100000100], [], [], [], [], [], [0x1000001000000, 0x100000000], [], [], [], [], [],
    [0x1000001000000, 0x100]],
   [[], [], [], [], [], [], [0x111101110000000, 0x111101011], [0x111101101000000, 0x111101011],
    [0x131101011000000, 0x131101011], [0x111100111000000, 0x111101011], [], [0x111001111000000,
    0x111101011], [0x110101111000000, 0x111101011], [0x101101311000000, 0x131101011],
    [0x11101111000000, 0x111101011], [], [0x111101111000000, 0x111103030], [0x111101111000000,
    0x111103003], [], [0x111101111000000, 0x111100033], [], [0x111101111000000, 0x111001011],
    [0x111101111000000, 0x110101011], [0x131101311000000, 0x101101011], [0x111101111000000,
    0x11101011]],
   [[], [], [], [], [], [], [0x11101110000000, 0x110101011], [0x11101101000000, 0x110101011],
    [0x31101011000000, 0x130101011], [0x11100111000000, 0x110101011], [], [0x11001111000000,
    0x110101011], [0x10101111000000, 0x110101011], [0x1101311000000, 0x130101011], [], [],
    [0x11101111000000, 0x110103030], [0x11101111000000, 0x110103003], [], [0x11101111000000,
    0x110100033], [], [0x11101111000000, 0x110001011], [], [0x31101311000000, 0x100101011],
    [0x11101111000000, 0x10101011]],
   [[], [], [], [], [], [], [0x101101010000000, 0x1100100], [0x101101001000000, 0x1100100], [],
    [0x101100011000000, 0x1100100], [], [0x101001011000000, 0x1100100], [0x100101011000000,
    0x1100100], [], [0x1101011000000, 0x1100100], [], [], [], [0x101101011000000, 0x1100000],
    [], [], [0x101101011000000, 0x1000100], [0x101101011000000, 0x100100], [], []],
   [[], [], [], [], [], [], [0x110101110000000, 0x101100011], [0x110101101000000, 0x101100011],
    [0x130101011000000, 0x101100011], [0x110100111000000, 0x101100011], [], [0x110001111000000,
    0x101100011], [], [0x100101311000000, 0x101100011], [0x10101111000000, 0x101100011], [],
    [0x110101111000000, 0x101100030], [0x110101111000000, 0x101100003], [], [], [],
    [0x110101111000000, 0x101000011], [0x110101111000000, 0x100100011], [], [0x110101111000000,
    0x1100011]]]

/-- The algebra $2348_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra2348 : Representable (ComplexAlgebra ra2348) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xff13d6f7c5041041, 0x1736bd0326d646ac])
    ra2348Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
