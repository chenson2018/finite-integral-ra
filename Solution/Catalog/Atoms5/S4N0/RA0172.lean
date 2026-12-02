/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0172
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $172_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra172`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra172 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra172)⟩⟧ 0x114105044c4c410536104c64c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $172_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra172Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x100000200], [], [], [], [], [], [0x2000000,
    0x200000100], [], [], [], [], [], [0x1000002000000, 0x300000000], [], [], [], [], [],
    [0x2000001000000, 0x300]],
   [[], [], [], [], [], [], [0x22001000000000, 0x100220], [], [], [0x32000001000000, 0x100320],
    [], [], [0x10002002000000, 0x200110], [0x1003002000000, 0x200110], [], [], [],
    [0x11002002000000, 0x300100], [0x11003002000000, 0x300010], [], [], [0x22001001000000,
    0x330], [], [], []],
   [[], [], [], [], [], [], [], [0x200200100000000, 0x1000002], [0x300200010000000, 0x1000002],
    [], [], [0x100000220000000, 0x2000001], [], [], [0x100320000000, 0x2000001], [],
    [0x100100220000000, 0x3000000], [], [], [], [], [], [0x200200110000000, 0x3], [], []],
   [[], [], [], [], [], [], [], [0x200100000000, 0x10002002], [0x200010000000, 0x10003002], [],
    [], [0x220000000, 0x20001001], [], [], [], [], [0x100220000000, 0x30001000], [], [],
    [0x100320000000, 0x30000001], [], [], [], [0x200110000000, 0x3003], []],
   [[], [], [], [], [], [], [0x2000000000000, 0x100000200], [], [], [], [], [], [0x2000000,
    0x200000100], [], [], [], [], [], [0x1000002000000, 0x300000000], [], [], [], [], [],
    [0x2000001000000, 0x300]]]

/-- The algebra $172_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra172 : Representable (ComplexAlgebra ra172) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x36104c64c5041041, 0x114105044c4c4105])
    ra172Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
