/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0610
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $610_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra610`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra610 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra610)⟩⟧ 0x1ad9bd0de8de418d9d13ded7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $610_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra610Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10001000], [], [], [], [], [], [], [0x1000001000000, 0x10000000], [], [], [],
    [0x1000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x110101110000000, 0x111101111], [0x110101101000000, 0x113101131],
    [0x110101011000000, 0x111101111], [0x110100111000000, 0x111101111], [], [0x330001111000000,
    0x111101111], [], [0x300301111000000, 0x111101111], [0x30301111000000, 0x111101111], [],
    [0x110101111000000, 0x111101110], [0x110101131000000, 0x113101101], [0x110101111000000,
    0x111101011], [0x110101111000000, 0x111100111], [], [0x110101111000000, 0x111001111],
    [0x110101131000000, 0x110101131], [0x110101111000000, 0x101101111], [0x110101111000000,
    0x11101111]],
   [[], [], [], [], [], [], [0x110001100000000, 0x1100011], [], [0x110001001000000, 0x1100011],
    [0x110000101000000, 0x1100011], [], [], [], [0x300001101000000, 0x1100011],
    [0x30001101000000, 0x1100011], [], [0x110001101000000, 0x1100010], [0x110001101000000,
    0x3100001], [], [], [], [0x110001101000000, 0x1000011], [0x110001101000000, 0x100031], [],
    []],
   [[], [], [], [], [], [], [0x1101110000000, 0x110101101], [0x3101101000000, 0x110101101],
    [0x1101011000000, 0x110101101], [0x1100111000000, 0x110101101], [], [0x3001111000000,
    0x110101101], [0x301131000000, 0x110101101], [], [], [], [0x1101111000000, 0x110101100], [],
    [0x1101111000000, 0x110101001], [0x1101111000000, 0x110100101], [], [0x1101111000000,
    0x110001101], [], [0x1101111000000, 0x100101101], [0x1101111000000, 0x10101101]],
   [[], [], [], [], [], [], [0x1101110000000, 0x110101101], [0x3101101000000, 0x110101101],
    [0x1101011000000, 0x110101101], [0x1100111000000, 0x110101101], [], [0x3001111000000,
    0x110101101], [0x301131000000, 0x110101101], [], [], [], [0x1101111000000, 0x110101100], [],
    [0x1101111000000, 0x110101001], [0x1101111000000, 0x110100101], [], [0x1101111000000,
    0x110001101], [], [0x1101111000000, 0x100101101], [0x1101111000000, 0x10101101]]]

/-- The algebra $610_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra610 : Representable (ComplexAlgebra ra610) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x9d13ded7c5041041, 0x1ad9bd0de8de418d])
    ra610Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
