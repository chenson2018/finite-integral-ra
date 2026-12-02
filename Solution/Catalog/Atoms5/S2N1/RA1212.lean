/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1212
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1212_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1212`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1212 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1212)⟩⟧ 0x1ecfbd0ffad643bdff11def7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1212_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1212Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10001000], [], [], [], [], [], [], [0x1000001000000, 0x10000000], [], [], [],
    [0x1000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x101101111], [0x111101101000000, 0x101101111],
    [0x111101011000000, 0x101101111], [0x311100111000000, 0x301103111], [], [0x111001111000000,
    0x101101111], [0x110101111000000, 0x101101111], [0x101101111000000, 0x101101111],
    [0x11103111000000, 0x301103111], [], [0x111101111000000, 0x101103330], [0x111101111000000,
    0x101103303], [0x344403444000000, 0x304403044], [0x344403444000000, 0x304400444], [],
    [0x111101111000000, 0x101001111], [0x111101111000000, 0x100101111], [], [0x444404444000000,
    0x4403333]],
   [[], [], [], [], [], [], [0x111101110000000, 0x101101111], [0x111101101000000, 0x101101111],
    [0x111101011000000, 0x101101111], [0x311100111000000, 0x301103111], [], [0x111001111000000,
    0x101101111], [0x110101111000000, 0x101101111], [0x101101111000000, 0x101101111],
    [0x11103111000000, 0x301103111], [], [0x111101111000000, 0x101103330], [0x111101111000000,
    0x101103303], [0x344403444000000, 0x304403044], [0x344403444000000, 0x304400444], [],
    [0x111101111000000, 0x101001111], [0x111101111000000, 0x100101111], [], [0x444404444000000,
    0x4403333]],
   [[], [], [], [], [], [], [0x111101110000000, 0x111101100], [0x111101101000000, 0x111101100],
    [0x111101011000000, 0x111101100], [0x311100111000000, 0x311103100], [], [0x111001111000000,
    0x111101100], [0x110101111000000, 0x111101100], [0x101101111000000, 0x111101100],
    [0x11103111000000, 0x311103100], [], [], [], [0x111101111000000, 0x111103000],
    [0x341103411000000, 0x341100400], [], [0x111101111000000, 0x111001100], [0x111101111000000,
    0x110101100], [0x111101111000000, 0x101101100], [0x444404444000000, 0x44403300]],
   [[], [], [], [], [], [], [0x11100110000000, 0x111101111], [0x11100101000000, 0x111101111],
    [0x11100011000000, 0x111101111], [], [], [0x11000111000000, 0x111101111], [0x10100111000000,
    0x111101111], [0x1100111000000, 0x111101111], [], [], [0x11100111000000, 0x111103330],
    [0x11100111000000, 0x111103303], [0x44400444000000, 0x344403044], [0x11100111000000,
    0x444400333], [], [0x11100111000000, 0x111001111], [0x11100111000000, 0x110101111],
    [0x11100111000000, 0x101101111], [0x11100111000000, 0x11103111]]]

/-- The algebra $1212_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1212 : Representable (ComplexAlgebra ra1212) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xff11def7c5041041, 0x1ecfbd0ffad643bd])
    ra1212Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
