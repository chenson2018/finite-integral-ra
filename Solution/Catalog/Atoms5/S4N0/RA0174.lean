/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0174
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $174_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra174`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra174 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra174)⟩⟧ 0x114105046446410555104657c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $174_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra174Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x200000100], [], [], [], [], [], [0x1000001000000, 0x300000000], [], [], [], [], [],
    [0x2000001000000, 0x300]],
   [[], [], [], [], [], [], [0x10101110000000, 0x100011], [0x10102101000000, 0x100021],
    [0x30103011000000, 0x100011], [0x30100321000000, 0x100021], [], [0x20001111000000,
    0x200011], [], [0x203311000000, 0x200011], [], [], [0x10101111000000, 0x300030],
    [0x10102121000000, 0x300003], [], [], [], [0x20201111000000, 0x33], [], [], []],
   [[], [], [], [], [], [], [0x101000100000000, 0x1000001], [], [0x301000001000000, 0x1000001],
    [], [], [], [0x200000101000000, 0x2000001], [], [0x2000301000000, 0x2000001], [],
    [0x101000101000000, 0x3000000], [], [], [], [], [], [0x202000101000000, 0x3], [], []],
   [[], [], [], [], [], [], [0x100010000000, 0x10001100], [0x100001000000, 0x10002100], [], [],
    [], [0x11000000, 0x20001100], [], [], [], [], [], [], [0x100011000000, 0x30003000],
    [0x100021000000, 0x30000300], [], [], [], [0x200011000000, 0x3300], []],
   [[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x200000100], [], [], [], [], [], [0x1000001000000, 0x300000000], [], [], [], [], [],
    [0x2000001000000, 0x300]]]

/-- The algebra $174_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra174 : Representable (ComplexAlgebra ra174) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x55104657c5041041, 0x1141050464464105])
    ra174Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
