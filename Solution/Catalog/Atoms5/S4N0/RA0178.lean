/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0178
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $178_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra178`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra178 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra178)⟩⟧ 0x114105046446410577104677c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $178_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra178Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x200000100], [], [], [], [], [], [0x1000001000000, 0x300000000], [], [], [], [], [],
    [0x2000001000000, 0x300]],
   [[], [], [], [], [], [], [0x11101110000000, 0x100011], [0x11102101000000, 0x100011],
    [0x31103011000000, 0x100011], [0x32100321000000, 0x100021], [], [0x11001111000000,
    0x200011], [0x10102111000000, 0x200011], [0x1103311000000, 0x200011], [], [],
    [0x11101111000000, 0x300030], [0x11102111000000, 0x300003], [], [], [], [0x22201111000000,
    0x33], [], [], []],
   [[], [], [], [], [], [], [0x101100110000000, 0x1000001], [0x201100101000000, 0x1000001],
    [0x301100011000000, 0x1000001], [], [], [0x101000111000000, 0x2000001], [0x200100111000000,
    0x2000001], [], [0x2100321000000, 0x2000001], [], [0x101100111000000, 0x3000000], [], [],
    [], [], [], [0x202200111000000, 0x3], [], []],
   [[], [], [], [], [], [], [0x100010000000, 0x10001100], [0x100001000000, 0x10002100], [], [],
    [], [0x11000000, 0x20001100], [], [], [], [], [], [], [0x100011000000, 0x30003000],
    [0x100021000000, 0x30000300], [], [], [], [0x200011000000, 0x3300], []],
   [[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x200000100], [], [], [], [], [], [0x1000001000000, 0x300000000], [], [], [], [], [],
    [0x2000001000000, 0x300]]]

/-- The algebra $178_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra178 : Representable (ComplexAlgebra ra178) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x77104677c5041041, 0x1141050464464105])
    ra178Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
