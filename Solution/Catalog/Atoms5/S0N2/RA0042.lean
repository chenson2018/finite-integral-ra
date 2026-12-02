/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0042
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $42_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra42`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra42 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra42)⟩⟧ 0x1ecfbd0ffad643bdef91deff85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $42_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra42Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x100000000000, 0x10001000], [], [], [], [0x10000000,
    0x10001000], [], [], [], [], [], [], [], [0x100010000000, 0x10000000], [], [], [],
    [0x100010000000, 0x1000], []],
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

/-- The algebra $42_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra42 : Representable (ComplexAlgebra ra42) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0xef91deff85041041, 0x1ecfbd0ffad643bd])
    ra42Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
