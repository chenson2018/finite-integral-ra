/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA2035
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $2035_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra2035`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra2035 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra2035)⟩⟧ 0x1332bd033f5e42b45d13ded7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $2035_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra2035Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x100000100], [], [], [], [], [], [0x1000001000000, 0x100000000], [], [], [], [], [],
    [0x1000001000000, 0x100]],
   [[], [], [], [], [], [], [0x110101110000000, 0x111101111], [0x110101101000000, 0x112101121],
    [0x110101011000000, 0x111101111], [0x110100111000000, 0x111101111], [], [0x220001111000000,
    0x111101111], [], [0x200201111000000, 0x111101111], [0x20201111000000, 0x111101111], [],
    [0x110101111000000, 0x111101110], [0x110101121000000, 0x112101101], [0x110101111000000,
    0x111101011], [0x110101111000000, 0x111100111], [], [0x110101111000000, 0x111001111],
    [0x110101121000000, 0x110101121], [0x110101111000000, 0x101101111], [0x110101111000000,
    0x11101111]],
   [[], [], [], [], [], [], [0x1001100000000, 0x10101101], [], [0x1001001000000, 0x10101101],
    [0x1000101000000, 0x10101101], [], [], [0x1101000000, 0x10101101], [], [], [],
    [0x1001101000000, 0x10101100], [], [0x1001101000000, 0x10101001], [0x1001101000000,
    0x10100101], [], [0x1001101000000, 0x10001101], [], [0x1001101000000, 0x101101], []],
   [[], [], [], [], [], [], [0x110101110000000, 0x1100111], [0x110101101000000, 0x2100121],
    [0x110101011000000, 0x1100111], [0x110100111000000, 0x1100111], [], [0x220001111000000,
    0x1100111], [], [0x200201111000000, 0x1100111], [0x20201111000000, 0x1100111], [],
    [0x110101111000000, 0x1100110], [0x110101121000000, 0x2100101], [0x110101111000000,
    0x1100011], [], [], [0x110101111000000, 0x1000111], [0x110101121000000, 0x100121], [], []],
   [[], [], [], [], [], [], [0x10101110000000, 0x100100011], [0x10101101000000, 0x100100021],
    [0x10101011000000, 0x100100011], [0x10100111000000, 0x100100011], [], [0x20001111000000,
    0x100100011], [], [0x201111000000, 0x100100011], [], [], [0x10101111000000, 0x100100010],
    [0x10101121000000, 0x100100001], [], [], [], [0x10101111000000, 0x100000011], [], [],
    [0x10101111000000, 0x100011]]]

/-- The algebra $2035_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra2035 : Representable (ComplexAlgebra ra2035) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x5d13ded7c5041041, 0x1332bd033f5e42b4])
    ra2035Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
