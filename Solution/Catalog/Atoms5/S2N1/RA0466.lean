/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0466
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $466_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra466`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra466 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra466)⟩⟧ 0x1adcbd0fe85e40943f13def7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $466_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra466Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10001000], [], [], [], [], [], [], [0x1000001000000, 0x10000000], [], [], [],
    [0x1000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x111101111], [0x111101101000000, 0x111101111],
    [0x111101011000000, 0x111101111], [0x111100111000000, 0x111101111], [], [0x111001111000000,
    0x111101111], [0x110101111000000, 0x111101111], [0x101101111000000, 0x111101111],
    [0x11101111000000, 0x111101111], [], [0x111101111000000, 0x111101110], [0x111101111000000,
    0x111101101], [0x111101111000000, 0x111101011], [0x111101111000000, 0x111100111], [],
    [0x111101111000000, 0x111001111], [0x111101111000000, 0x110101111], [0x111101111000000,
    0x101101111], [0x111101111000000, 0x11101111]],
   [[], [], [], [], [], [], [0x101110000000, 0x101001], [0x101101000000, 0x101001],
    [0x101011000000, 0x101001], [0x100111000000, 0x101001], [], [0x1111000000, 0x101001], [],
    [], [], [], [0x101111000000, 0x101000], [], [], [0x101111000000, 0x100001], [],
    [0x101111000000, 0x1001], [], [], []],
   [[], [], [], [], [], [], [0x10101110000000, 0x110101101], [0x10101101000000, 0x110101101],
    [0x10101011000000, 0x110101101], [0x10100111000000, 0x110101101], [], [0x10001111000000,
    0x110101101], [], [0x101111000000, 0x110101101], [], [], [0x10101111000000, 0x110101100],
    [], [0x10101111000000, 0x110101001], [0x10101111000000, 0x110100101], [], [0x10101111000000,
    0x110001101], [], [0x10101111000000, 0x100101101], [0x10101111000000, 0x10101101]],
   [[], [], [], [], [], [], [0x101110000000, 0x111101101], [0x101101000000, 0x111101101],
    [0x101011000000, 0x111101101], [0x100111000000, 0x111101101], [], [0x1111000000,
    0x111101101], [], [], [], [], [0x101111000000, 0x111101100], [], [0x101111000000,
    0x111101001], [0x101111000000, 0x111100101], [], [0x101111000000, 0x111001101],
    [0x101111000000, 0x110101101], [0x101111000000, 0x101101101], [0x101111000000, 0x11101101]]]

/-- The algebra $466_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra466 : Representable (ComplexAlgebra ra466) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x3f13def7c5041041, 0x1adcbd0fe85e4094])
    ra466Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
