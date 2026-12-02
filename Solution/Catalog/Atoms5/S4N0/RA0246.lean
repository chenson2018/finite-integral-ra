/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0246
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $246_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra246`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra246 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra246)⟩⟧ 0x114105047dce411df7104e77c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $246_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra246Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x200000100], [], [], [], [], [], [0x1000001000000, 0x300000000], [], [], [], [], [],
    [0x2000001000000, 0x300]],
   [[], [], [], [], [], [], [0x11101110000000, 0x100111], [0x11102101000000, 0x100111],
    [0x11103011000000, 0x100111], [0x32100321000000, 0x100321], [], [0x11001111000000,
    0x200111], [0x10102111000000, 0x200111], [0x1103111000000, 0x200111], [], [],
    [0x11101111000000, 0x300110], [0x11102111000000, 0x300101], [0x11103111000000, 0x300011],
    [], [], [0x22201111000000, 0x333], [], [], []],
   [[], [], [], [], [], [], [0x111100110000000, 0x1000111], [0x211100101000000, 0x1000111],
    [0x311100011000000, 0x1000111], [], [], [0x111000111000000, 0x2000111], [0x210100111000000,
    0x2000111], [0x301100111000000, 0x2000111], [0x32100321000000, 0x2000321], [],
    [0x111100111000000, 0x3000110], [0x211100111000000, 0x3000101], [0x311100111000000,
    0x3000011], [], [], [], [0x222200111000000, 0x333], [], []],
   [[], [], [], [], [], [], [0x11100110000000, 0x10001111], [0x11100101000000, 0x10002111],
    [0x11100011000000, 0x10003111], [], [], [0x11000111000000, 0x20001111], [0x10100111000000,
    0x20002111], [0x1100111000000, 0x20003111], [], [], [0x11100111000000, 0x30001110],
    [0x11100111000000, 0x30002101], [0x11100111000000, 0x30003011], [0x32100321000000,
    0x30000321], [], [], [], [0x22200111000000, 0x3333], []],
   [[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x200000100], [], [], [], [], [], [0x1000001000000, 0x300000000], [], [], [], [], [],
    [0x2000001000000, 0x300]]]

/-- The algebra $246_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra246 : Representable (ComplexAlgebra ra246) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xf7104e77c5041041, 0x114105047dce411d])
    ra246Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
