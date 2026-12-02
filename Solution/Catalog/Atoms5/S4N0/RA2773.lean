/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2773
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $2773_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2773`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2773 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2773)⟩⟧ 0x1fb6bd0b3f5e46b47f13def7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $2773_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra2773Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x100000100], [], [], [], [], [], [0x1000001000000, 0x100000000], [], [], [], [], [],
    [0x1000001000000, 0x100]],
   [[], [], [], [], [], [], [0x111101110000000, 0x111101111], [0x111101101000000, 0x111101111],
    [0x111101011000000, 0x111101111], [0x111100111000000, 0x111101111], [], [0x111001111000000,
    0x111101111], [0x110101111000000, 0x111101111], [0x101101111000000, 0x111101111],
    [0x11101111000000, 0x111101111], [], [0x111101111000000, 0x111101110], [0x111101111000000,
    0x111101101], [0x111101111000000, 0x111101011], [0x111101111000000, 0x111100111], [],
    [0x111101111000000, 0x111001111], [0x111101111000000, 0x110101111], [0x111101111000000,
    0x101101111], [0x111101111000000, 0x11101111]],
   [[], [], [], [], [], [], [0x1101110000000, 0x110101101], [0x1101101000000, 0x110101101],
    [0x1101011000000, 0x110101101], [0x1100111000000, 0x110101101], [], [0x1001111000000,
    0x110101101], [0x101111000000, 0x110101101], [], [], [], [0x1101111000000, 0x110101100], [],
    [0x1101111000000, 0x110101001], [0x1101111000000, 0x110100101], [], [0x1101111000000,
    0x110001101], [], [0x1101111000000, 0x100101101], [0x1101111000000, 0x10101101]],
   [[], [], [], [], [], [], [0x110101110000000, 0x101100111], [0x110101101000000, 0x101100111],
    [0x110101011000000, 0x101100111], [0x110100111000000, 0x101100111], [], [0x110001111000000,
    0x101100111], [], [0x100101111000000, 0x101100111], [0x10101111000000, 0x101100111], [],
    [0x110101111000000, 0x101100110], [0x110101111000000, 0x101100101], [0x110101111000000,
    0x101100011], [], [], [0x110101111000000, 0x101000111], [0x110101111000000, 0x100100111],
    [], [0x110101111000000, 0x1100111]],
   [[], [], [], [], [], [], [0x110101110000000, 0x111101011], [0x110101101000000, 0x111101011],
    [0x110101011000000, 0x111101011], [0x110100111000000, 0x111101011], [], [0x110001111000000,
    0x111101011], [], [0x100101111000000, 0x111101011], [0x10101111000000, 0x111101011], [],
    [0x110101111000000, 0x111101010], [0x110101111000000, 0x111101001], [], [0x110101111000000,
    0x111100011], [], [0x110101111000000, 0x111001011], [0x110101111000000, 0x110101011],
    [0x110101111000000, 0x101101011], [0x110101111000000, 0x11101011]]]

/-- The algebra $2773_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra2773 : Representable (ComplexAlgebra ra2773) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x7f13def7c5041041, 0x1fb6bd0b3f5e46b4])
    ra2773Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
