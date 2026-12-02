/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0489
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $489_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra489`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra489 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra489)⟩⟧ 0x311b9010cdc418dff139cf1c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $489_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra489Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x200000200], [], [], [], [], [], [0x1000000,
    0x200000200], [], [], [], [], [], [0x2000002000000, 0x100000000], [], [], [], [], [],
    [0x2000002000000, 0x100]],
   [[], [], [], [], [], [], [0x222200010000000, 0x222002220], [0x222100001000000, 0x222002220],
    [], [], [], [0x222000011000000, 0x222002220], [0x220200011000000, 0x222002220],
    [0x102200012000000, 0x112001120], [0x12200012000000, 0x112001120], [], [],
    [0x222100022000000, 0x111001100], [0x112200022000000, 0x111001010], [0x112200022000000,
    0x111000110], [], [], [0x222100022000000, 0x110001110], [0x112200022000000, 0x101001110],
    [0x112200022000000, 0x11001110]],
   [[], [], [], [], [], [], [0x222202210000000, 0x2200022], [0x222201101000000, 0x2200022],
    [0x112201012000000, 0x2200022], [0x112200112000000, 0x2200022], [], [0x222002211000000,
    0x2200022], [0x220201111000000, 0x2200022], [0x102201112000000, 0x2200022],
    [0x12201112000000, 0x2200022], [], [0x222102222000000, 0x1100010], [0x222102222000000,
    0x1100001], [], [], [], [0x222102222000000, 0x1000011], [0x222102222000000, 0x100011], [],
    []],
   [[], [], [], [], [], [], [], [0x2201100000000, 0x200002], [0x2201010000000, 0x200002],
    [0x2200110000000, 0x200002], [], [0x2002210000000, 0x200002], [0x201110000000, 0x200002],
    [], [], [], [0x2102220000000, 0x100000], [], [], [], [], [0x2102220000000, 0x1], [], [], []],
   [[], [], [], [], [], [], [], [0x2201100000000, 0x200002], [0x2201010000000, 0x200002],
    [0x2200110000000, 0x200002], [], [0x2002210000000, 0x200002], [0x201110000000, 0x200002],
    [], [], [], [0x2102220000000, 0x100000], [], [], [], [], [0x2102220000000, 0x1], [], [], []]]

/-- The algebra $489_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra489 : Representable (ComplexAlgebra ra489) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xff139cf1c5041041, 0x311b9010cdc418d])
    ra489Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
