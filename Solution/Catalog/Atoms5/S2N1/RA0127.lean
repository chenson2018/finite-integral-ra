/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0127
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $127_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra127`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra127 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra127)⟩⟧ 0x219310188984109f2131820c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $127_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra127Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x30003000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000003000000, 0x10000000], [], [], [],
    [0x2000003000000, 0x1000], []],
   [[], [], [], [], [], [], [0x2000000000000, 0x330003300], [], [], [], [], [], [0x2000000,
    0x220002200], [], [], [], [], [], [0x2000003000000, 0x110001000], [0x2000003000000,
    0x110000100], [], [], [], [0x2000003000000, 0x100001100], [0x2000003000000, 0x10001100]],
   [[], [], [], [], [], [], [], [0x222200000000000, 0x3000030], [], [], [], [0x332000020000000,
    0x2000020], [0x220200020000000, 0x2000020], [0x102300020000000, 0x2000020],
    [0x12300020000000, 0x2000020], [], [], [0x222200030000000, 0x1000000], [], [], [], [],
    [0x222200030000000, 0x10], [], []],
   [[], [], [], [], [], [], [], [], [0x2001000000000, 0x300003], [0x2000100000000, 0x300003],
    [], [], [0x2200000000, 0x200002], [], [], [], [0x2003300000000, 0x100000], [], [], [], [],
    [0x2003300000000, 0x1], [], [], []],
   [[], [], [], [], [], [], [], [], [0x2001000000000, 0x300003], [0x2000100000000, 0x300003],
    [], [], [0x2200000000, 0x200002], [], [], [], [0x2003300000000, 0x100000], [], [], [], [],
    [0x2003300000000, 0x1], [], [], []]]

/-- The algebra $127_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra127 : Representable (ComplexAlgebra ra127) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xf2131820c5041041, 0x219310188984109])
    ra127Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
