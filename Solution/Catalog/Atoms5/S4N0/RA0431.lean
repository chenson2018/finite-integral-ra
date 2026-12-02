/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0431
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $431_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra431`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra431 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra431)⟩⟧ 0x310b9010c5c40843e139ce0c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $431_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra431Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x200000200], [], [], [], [], [], [0x2000000,
    0x100000100], [], [], [], [], [], [0x1000002000000, 0x100000000], [], [], [], [], [],
    [0x1000002000000, 0x100]],
   [[], [], [], [], [], [], [0x222000000000000, 0x222002220], [], [], [], [], [],
    [0x110000002000000, 0x111001110], [0x101000002000000, 0x111001110], [0x11000002000000,
    0x111001110], [], [], [0x111000002000000, 0x111001100], [0x111000002000000, 0x111001010],
    [0x111000002000000, 0x111000110], [], [], [0x111000002000000, 0x110001110],
    [0x111000002000000, 0x101001110], [0x111000002000000, 0x11001110]],
   [[], [], [], [], [], [], [], [0x201100000000, 0x200002], [0x201010000000, 0x200002],
    [0x200110000000, 0x200002], [], [0x2220000000, 0x100001], [], [], [], [], [0x102220000000,
    0x100000], [], [], [], [], [0x102220000000, 0x1], [], [], []],
   [[], [], [], [], [], [], [], [0x201100000000, 0x200002], [0x201010000000, 0x200002],
    [0x200110000000, 0x200002], [], [0x2220000000, 0x100001], [], [], [], [], [0x102220000000,
    0x100000], [], [], [], [], [0x102220000000, 0x1], [], [], []],
   [[], [], [], [], [], [], [], [0x201100000000, 0x200002], [0x201010000000, 0x200002],
    [0x200110000000, 0x200002], [], [0x2220000000, 0x100001], [], [], [], [], [0x102220000000,
    0x100000], [], [], [], [], [0x102220000000, 0x1], [], [], []]]

/-- The algebra $431_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra431 : Representable (ComplexAlgebra ra431) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x3e139ce0c5041041, 0x310b9010c5c4084])
    ra431Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
