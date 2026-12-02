/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1660
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1660_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1660`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1660 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1660)⟩⟧ 0x1f95bd0935d6459dff13d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1660_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1660Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x100000100], [], [], [], [], [], [0x1000001000000, 0x100000000], [], [], [], [], [],
    [0x1000001000000, 0x100]],
   [[], [], [], [], [], [], [0x111101110000000, 0x111101011], [0x111101101000000, 0x111101011],
    [0x121101011000000, 0x121101011], [0x111100111000000, 0x111101011], [], [0x111001111000000,
    0x111101011], [0x110101111000000, 0x111101011], [0x101101211000000, 0x121101011],
    [0x11101111000000, 0x111101011], [], [0x111101111000000, 0x111102020], [0x111101111000000,
    0x111102002], [], [0x111101111000000, 0x111100022], [], [0x111101111000000, 0x111001011],
    [0x111101111000000, 0x110101011], [0x121101211000000, 0x101101011], [0x111101111000000,
    0x11101011]],
   [[], [], [], [], [], [], [0x111101110000000, 0x101100111], [0x111101101000000, 0x101100111],
    [0x121101011000000, 0x101100211], [0x111100111000000, 0x101100111], [], [0x111001111000000,
    0x101100111], [0x110101111000000, 0x101100111], [0x101101211000000, 0x101100211],
    [0x11101111000000, 0x101100111], [], [0x111101111000000, 0x101100220], [0x111101111000000,
    0x101100202], [0x121101211000000, 0x101100022], [], [], [0x111101111000000, 0x101000111],
    [0x111101111000000, 0x100100111], [], [0x111101111000000, 0x1100111]],
   [[], [], [], [], [], [], [0x11101010000000, 0x100100110], [0x11101001000000, 0x100100110],
    [], [0x11100011000000, 0x100100110], [], [0x11001011000000, 0x100100110], [0x10101011000000,
    0x100100110], [0x1101011000000, 0x100100210], [], [], [], [0x11101011000000, 0x100100200],
    [0x21101011000000, 0x100100020], [], [], [0x11101011000000, 0x100000110], [], [],
    [0x11101011000000, 0x100110]],
   [[], [], [], [], [], [], [0x101101110000000, 0x111101001], [0x101101101000000, 0x111101001],
    [0x101101011000000, 0x121101001], [0x101100111000000, 0x111101001], [], [0x101001111000000,
    0x111101001], [0x100101111000000, 0x111101001], [], [0x1101111000000, 0x111101001], [],
    [0x101101111000000, 0x111102000], [], [], [0x101101111000000, 0x111100002], [],
    [0x101101111000000, 0x111001001], [0x101101111000000, 0x110101001], [0x101101211000000,
    0x101101001], [0x101101111000000, 0x11101001]]]

/-- The algebra $1660_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1660 : Representable (ComplexAlgebra ra1660) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xff13d6f7c5041041, 0x1f95bd0935d6459d])
    ra1660Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
