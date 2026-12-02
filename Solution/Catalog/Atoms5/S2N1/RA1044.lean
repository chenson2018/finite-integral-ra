/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1044
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1044_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1044`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1044 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1044)⟩⟧ 0x1eeebd0ffb5646b45d11ded7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1044_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1044Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10001000], [], [], [], [], [], [], [0x1000001000000, 0x10000000], [], [], [],
    [0x1000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x110101110000000, 0x101101111], [0x110101101000000, 0x102101121],
    [0x110101011000000, 0x101101111], [0x310100111000000, 0x301103111], [], [0x220001111000000,
    0x101101111], [], [0x200201111000000, 0x101101111], [0x20203111000000, 0x301103111], [],
    [0x110101111000000, 0x101103330], [0x110101121000000, 0x102103303], [0x440404434000000,
    0x403404034], [0x440404434000000, 0x403400434], [], [0x110101111000000, 0x101001111],
    [0x110101121000000, 0x100101121], [], [0x330304444000000, 0x4404444]],
   [[], [], [], [], [], [], [0x1001100000000, 0x110101101], [], [0x1001001000000, 0x110101101],
    [0x1000101000000, 0x310103101], [], [], [0x1101000000, 0x110101101], [], [], [],
    [0x1001101000000, 0x110103300], [], [0x4003404000000, 0x340403004], [0x4003404000000,
    0x340400404], [], [0x1001101000000, 0x110001101], [], [0x1001101000000, 0x100101101],
    [0x3004404000000, 0x40404404]],
   [[], [], [], [], [], [], [0x110101110000000, 0x111101110], [0x110101101000000, 0x112101120],
    [0x110101011000000, 0x111101110], [0x310100111000000, 0x311103110], [], [0x220001111000000,
    0x111101110], [], [0x200201111000000, 0x111101110], [0x20203111000000, 0x311103110], [], [],
    [0x110101121000000, 0x112103300], [0x110101111000000, 0x111103030], [0x440404434000000,
    0x443400430], [], [0x110101111000000, 0x111001110], [0x110101121000000, 0x110101120],
    [0x110101111000000, 0x101101110], [0x330304444000000, 0x44404440]],
   [[], [], [], [], [], [], [0x110100110000000, 0x111101111], [0x110100101000000, 0x112101121],
    [0x110100011000000, 0x111101111], [], [], [0x220000111000000, 0x111101111], [],
    [0x200200111000000, 0x111101111], [0x20200111000000, 0x311103111], [], [0x110100111000000,
    0x111103330], [0x110100121000000, 0x112103303], [0x440400434000000, 0x443404034],
    [0x440400434000000, 0x443400434], [], [0x110100111000000, 0x111001111], [0x110100121000000,
    0x110101121], [0x110100111000000, 0x101101111], [0x310100111000000, 0x11103111]]]

/-- The algebra $1044_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1044 : Representable (ComplexAlgebra ra1044) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x5d11ded7c5041041, 0x1eeebd0ffb5646b4])
    ra1044Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
