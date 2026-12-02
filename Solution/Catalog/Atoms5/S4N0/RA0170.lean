/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0170
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $170_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra170`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra170 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra170)⟩⟧ 0x114105044444410577104475c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $170_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra170Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000200], [], [], [], [], [], [0x1000000,
    0x200000100], [], [], [], [], [], [0x1000002000000, 0x300000000], [], [], [], [], [],
    [0x2000001000000, 0x300]],
   [[], [], [], [], [], [], [0x21201010000000, 0x100020], [0x12102001000000, 0x100020], [],
    [0x32100021000000, 0x100020], [], [0x22001011000000, 0x200010], [0x10202011000000,
    0x200010], [0x1203012000000, 0x200010], [], [], [], [0x11102022000000, 0x300000], [], [],
    [], [0x22201011000000, 0x30], [], [], []],
   [[], [], [], [], [], [], [0x101200210000000, 0x1000002], [0x202100101000000, 0x1000002],
    [0x301200012000000, 0x1000002], [], [], [0x102000211000000, 0x2000001], [0x200200111000000,
    0x2000001], [], [0x2100321000000, 0x2000001], [], [0x101100222000000, 0x3000000], [], [],
    [], [], [], [0x202200111000000, 0x3], [], []],
   [[], [], [], [], [], [], [], [0x100000000000, 0x10002000], [], [], [], [0x10000000,
    0x20001000], [], [], [], [], [], [], [], [0x100020000000, 0x30000000], [], [], [],
    [0x200010000000, 0x3000], []],
   [[], [], [], [], [], [], [0x1000000000000, 0x100000200], [], [], [], [], [], [0x1000000,
    0x200000100], [], [], [], [], [], [0x1000002000000, 0x300000000], [], [], [], [], [],
    [0x2000001000000, 0x300]]]

/-- The algebra $170_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra170 : Representable (ComplexAlgebra ra170) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x77104475c5041041, 0x1141050444444105])
    ra170Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
