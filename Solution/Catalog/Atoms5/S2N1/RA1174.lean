/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1174
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1174_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1174`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1174 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1174)⟩⟧ 0x1edbbd0dfade43ad9d13ded7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1174_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1174Strategy : List (List (List ℕ)) :=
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
   [[], [], [], [], [], [], [0x110001100000000, 0x101100111], [], [0x110001001000000,
    0x101100111], [0x110000101000000, 0x101100111], [], [], [], [0x300001101000000,
    0x101100111], [0x30001101000000, 0x101100111], [], [0x110001101000000, 0x101100110],
    [0x110001101000000, 0x103100101], [0x110001101000000, 0x101100011], [], [],
    [0x110001101000000, 0x101000111], [0x110001101000000, 0x100100131], [], [0x110001101000000,
    0x1100111]],
   [[], [], [], [], [], [], [0x101101110000000, 0x111101101], [0x103101101000000, 0x113101101],
    [0x101101011000000, 0x111101101], [0x101100111000000, 0x111101101], [], [0x303001111000000,
    0x111101101], [0x400301131000000, 0x113101101], [], [0x3301111000000, 0x111101101], [],
    [0x101101111000000, 0x111101100], [], [0x101101111000000, 0x111101001], [0x101101111000000,
    0x111100101], [], [0x101101111000000, 0x111001101], [0x104101131000000, 0x110101101],
    [0x101101111000000, 0x101101101], [0x101101111000000, 0x11101101]],
   [[], [], [], [], [], [], [0x11101110000000, 0x110101111], [0x13101101000000, 0x110101131],
    [0x11101011000000, 0x110101111], [0x11100111000000, 0x110101111], [], [0x33001111000000,
    0x110101111], [0x30301131000000, 0x110101141], [0x4301111000000, 0x110101111], [], [],
    [0x11101111000000, 0x110101110], [0x13101131000000, 0x110101101], [0x11101111000000,
    0x110101011], [0x11101111000000, 0x110100111], [], [0x11101111000000, 0x110001111], [],
    [0x11101111000000, 0x100101111], [0x11101111000000, 0x10101111]]]

/-- The algebra $1174_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1174 : Representable (ComplexAlgebra ra1174) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x9d13ded7c5041041, 0x1edbbd0dfade43ad])
    ra1174Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
