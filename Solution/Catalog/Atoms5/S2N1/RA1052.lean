/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1052
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1052_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1052`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1052 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1052)⟩⟧ 0x1eeebd0ffb5646b47f11def7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1052_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1052Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10001000], [], [], [], [], [], [], [0x1000001000000, 0x10000000], [], [], [],
    [0x1000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x101101111], [0x111101101000000, 0x101101111],
    [0x111101011000000, 0x101101111], [0x211100111000000, 0x301103111], [], [0x111001111000000,
    0x101101111], [0x110101111000000, 0x101101111], [0x101101111000000, 0x101101111],
    [0x11103111000000, 0x301103111], [], [0x111101111000000, 0x101103320], [0x111101111000000,
    0x101103303], [0x344403444000000, 0x304403044], [0x344403444000000, 0x304400444], [],
    [0x111101111000000, 0x101001111], [0x111101111000000, 0x100101111], [], [0x344404444000000,
    0x4403444]],
   [[], [], [], [], [], [], [0x1101110000000, 0x110101101], [0x1101101000000, 0x110101101],
    [0x1101011000000, 0x110101101], [0x1100111000000, 0x310103101], [], [0x1001111000000,
    0x110101101], [0x101111000000, 0x110101101], [], [], [], [0x1101111000000, 0x110103300], [],
    [0x4403444000000, 0x340403004], [0x4403444000000, 0x340400404], [], [0x1101111000000,
    0x110001101], [], [0x1101111000000, 0x100101101], [0x4404444000000, 0x40403303]],
   [[], [], [], [], [], [], [0x110101110000000, 0x111101110], [0x110101101000000, 0x111101110],
    [0x110101011000000, 0x111101110], [0x210100111000000, 0x311103110], [], [0x110001111000000,
    0x111101110], [], [0x100101111000000, 0x111101110], [0x10103111000000, 0x311103110], [], [],
    [0x110101111000000, 0x111103300], [0x110101111000000, 0x111103030], [0x340403444000000,
    0x344400440], [], [0x110101111000000, 0x111001110], [0x110101111000000, 0x110101110],
    [0x110101111000000, 0x101101110], [0x340404444000000, 0x44403440]],
   [[], [], [], [], [], [], [0x110100110000000, 0x111101111], [0x110100101000000, 0x111101111],
    [0x110100011000000, 0x111101111], [], [], [0x110000111000000, 0x111101111], [],
    [0x100100111000000, 0x111101111], [0x10100111000000, 0x311103111], [], [0x110100111000000,
    0x111103320], [0x110100111000000, 0x111103303], [0x340400444000000, 0x344403044],
    [0x340400444000000, 0x344400444], [], [0x110100111000000, 0x111001111], [0x110100111000000,
    0x110101111], [0x110100111000000, 0x101101111], [0x310100111000000, 0x11103111]]]

/-- The algebra $1052_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1052 : Representable (ComplexAlgebra ra1052) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x7f11def7c5041041, 0x1eeebd0ffb5646b4])
    ra1052Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
