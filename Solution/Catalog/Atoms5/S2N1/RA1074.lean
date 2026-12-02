/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1074
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1074_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1074`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1074 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1074)⟩⟧ 0x16febd0fbb5e46b45d13ded7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1074_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1074Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10001000], [], [], [], [], [], [], [0x1000001000000, 0x10000000], [], [], [],
    [0x1000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x110101110000000, 0x111101111], [0x110101101000000, 0x112101121],
    [0x110101011000000, 0x111101111], [0x110100111000000, 0x111101111], [], [0x220001111000000,
    0x111101111], [], [0x200201111000000, 0x111101111], [0x20201111000000, 0x111101111], [],
    [0x110101111000000, 0x111101110], [0x110101121000000, 0x112101101], [0x110101111000000,
    0x111101011], [0x110101111000000, 0x111100111], [], [0x110101111000000, 0x111001111],
    [0x110101121000000, 0x110101121], [0x110101111000000, 0x101101111], [0x110101111000000,
    0x11101111]],
   [[], [], [], [], [], [], [0x1001100000000, 0x110101101], [], [0x1001001000000, 0x110101101],
    [0x1000101000000, 0x110101101], [], [], [0x1101000000, 0x110101101], [], [], [],
    [0x1001101000000, 0x110101100], [], [0x1001101000000, 0x110101001], [0x1001101000000,
    0x110100101], [], [0x1001101000000, 0x110001101], [], [0x1001101000000, 0x100101101],
    [0x1001101000000, 0x10101101]],
   [[], [], [], [], [], [], [0x110101110000000, 0x11101111], [0x110101101000000, 0x12101121],
    [0x110101011000000, 0x11101111], [0x110100111000000, 0x11101111], [], [0x220001111000000,
    0x11101111], [], [0x200201111000000, 0x11101111], [0x20201111000000, 0x11101111], [],
    [0x110101111000000, 0x11101110], [0x110101121000000, 0x12101101], [0x110101111000000,
    0x11101011], [0x110101111000000, 0x11100111], [], [0x110101111000000, 0x11001111],
    [0x110101121000000, 0x10101121], [0x110101111000000, 0x1101111], []],
   [[], [], [], [], [], [], [0x110101110000000, 0x111101011], [0x110101101000000, 0x112101021],
    [0x110101011000000, 0x111101011], [0x110100111000000, 0x111101011], [], [0x220001111000000,
    0x111101011], [], [0x200201111000000, 0x111101011], [0x20201111000000, 0x111101011], [],
    [0x110101111000000, 0x111101010], [0x110101121000000, 0x112101001], [], [0x110101111000000,
    0x111100011], [], [0x110101111000000, 0x111001011], [0x110101121000000, 0x110101021],
    [0x110101111000000, 0x101101011], [0x110101111000000, 0x11101011]]]

/-- The algebra $1074_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1074 : Representable (ComplexAlgebra ra1074) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x5d13ded7c5041041, 0x16febd0fbb5e46b4])
    ra1074Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
