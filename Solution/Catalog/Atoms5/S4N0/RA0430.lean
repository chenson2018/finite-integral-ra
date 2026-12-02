/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0430
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $430_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra430`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra430 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra430)⟩⟧ 0x1fc5ad0c7dce459dff12cef7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $430_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra430Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x100000100], [], [], [], [], [], [0x1000001000000, 0x400000000], [], [], [], [], [],
    [0x1000001000000, 0x300]],
   [[], [], [], [], [], [], [0x111101110000000, 0x101100111], [0x111101101000000, 0x101100111],
    [0x431104011000000, 0x401100311], [0x431100311000000, 0x401100311], [], [0x111001111000000,
    0x101100111], [0x110101111000000, 0x101100111], [0x401104311000000, 0x401100311],
    [0x31104311000000, 0x401100311], [], [0x111101111000000, 0x404400330], [0x111101111000000,
    0x404400303], [0x333303333000000, 0x303300033], [], [], [0x111101111000000, 0x404000333],
    [0x111101111000000, 0x400400333], [], [0x444404444000000, 0x4400444]],
   [[], [], [], [], [], [], [0x111101110000000, 0x101100111], [0x111101101000000, 0x101100111],
    [0x431104011000000, 0x401100311], [0x431100311000000, 0x401100311], [], [0x111001111000000,
    0x101100111], [0x110101111000000, 0x101100111], [0x401104311000000, 0x401100311],
    [0x31104311000000, 0x401100311], [], [0x111101111000000, 0x404400330], [0x111101111000000,
    0x404400303], [0x333303333000000, 0x303300033], [], [], [0x111101111000000, 0x404000333],
    [0x111101111000000, 0x400400333], [], [0x444404444000000, 0x4400444]],
   [[], [], [], [], [], [], [0x11100110000000, 0x110001111], [0x11100101000000, 0x110001111],
    [0x11100011000000, 0x440003333], [], [], [0x11000111000000, 0x110001111], [0x10100111000000,
    0x110001111], [0x1100111000000, 0x440003333], [], [], [0x31100311000000, 0x430004310],
    [0x31100311000000, 0x430004301], [0x11100111000000, 0x440003033], [0x31100311000000,
    0x430000311], [], [], [], [0x11100111000000, 0x400003333], [0x44400444000000, 0x40004444]],
   [[], [], [], [], [], [], [0x101101010000000, 0x111101100], [0x101101001000000, 0x111101100],
    [], [0x101100011000000, 0x444403300], [], [0x101001011000000, 0x111101100],
    [0x100101011000000, 0x111101100], [], [0x1101011000000, 0x444403300], [], [], [],
    [0x303303033000000, 0x333303000], [0x101101011000000, 0x444400300], [], [0x401104011000000,
    0x431004300], [0x401104011000000, 0x430104300], [0x401104011000000, 0x401104300],
    [0x101101011000000, 0x44403300]]]

/-- The algebra $430_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra430 : Representable (ComplexAlgebra ra430) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xff12cef7c5041041, 0x1fc5ad0c7dce459d])
    ra430Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
