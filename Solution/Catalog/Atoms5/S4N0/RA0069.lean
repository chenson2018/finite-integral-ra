/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0069
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $69_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra69`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra69 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra69)⟩⟧ 0x1f84250835824418d1124217c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $69_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra69Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x400000200], [], [], [], [], [], [0x2000001000000, 0x400000000], [], [], [], [], [],
    [0x4000001000000, 0x400]],
   [[], [], [], [], [], [], [0x101110000000, 0x100100001], [0x104201000000, 0x400100001],
    [0x104021000000, 0x400100001], [0x100441000000, 0x100100001], [], [0x1111000000,
    0x400400002], [], [], [], [], [0x201111000000, 0x400400000], [], [], [], [],
    [0x401111000000, 0x100000004], [], [], [0x401441000000, 0x100004]],
   [[], [], [], [], [], [], [0x11000000000000, 0x100000110], [], [], [], [], [],
    [0x20000001000000, 0x400000220], [0x2000001000000, 0x400000220], [], [], [],
    [0x22000001000000, 0x400000200], [0x22000001000000, 0x400000020], [], [], [], [], [],
    [0x44000001000000, 0x440]],
   [[], [], [], [], [], [], [0x11000000000000, 0x100000110], [], [], [], [], [],
    [0x20000001000000, 0x400000220], [0x2000001000000, 0x400000220], [], [], [],
    [0x22000001000000, 0x400000200], [0x22000001000000, 0x400000020], [], [], [], [], [],
    [0x44000001000000, 0x440]],
   [[], [], [], [], [], [], [0x100001000000000, 0x111101000], [], [], [0x100000001000000,
    0x144101000], [], [], [], [], [0x1001000000, 0x444402000], [], [], [], [],
    [0x200001001000000, 0x444400000], [], [0x400001001000000, 0x111004000], [0x400004001000000,
    0x420104000], [0x400004001000000, 0x402104000], [0x400001001000000, 0x44104000]]]

/-- The algebra $69_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra69 : Representable (ComplexAlgebra ra69) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xd1124217c5041041, 0x1f84250835824418])
    ra69Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
