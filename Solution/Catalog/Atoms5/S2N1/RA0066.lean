/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0066
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $66_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra66`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra66 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra66)⟩⟧ 0x10c9250da0824109f2104a26c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $66_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra66Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x10001000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x2001100000000, 0x101001], [], [0x2003001000000, 0x103001],
    [0x2000401000000, 0x103001], [], [], [0x2202000000, 0x202002], [], [], [], [0x2001101000000,
    0x403000], [], [], [0x2004404000000, 0x400004], [], [0x2001101000000, 0x3003], [], [], []],
   [[], [], [], [], [], [], [], [0x222200000000000, 0x1000010], [], [], [], [0x112000020000000,
    0x2000020], [0x220200020000000, 0x2000020], [0x302100020000000, 0x2000020],
    [0x42100020000000, 0x2000020], [], [], [0x222200010000000, 0x4000000], [], [], [], [],
    [0x222200010000000, 0x30], [], []],
   [[], [], [], [], [], [], [0x2000100000000, 0x10001100], [], [0x2000001000000, 0x10003100],
    [], [], [], [0x202000000, 0x20002200], [], [], [], [], [], [0x2000101000000, 0x40003000],
    [0x2000401000000, 0x40000400], [], [], [], [0x2000101000000, 0x3300], []],
   [[], [], [], [], [], [], [0x2000000000000, 0x110101000], [], [], [], [], [], [0x2000000,
    0x220202000], [], [], [], [], [], [], [0x2000001000000, 0x440400000], [], [0x2000001000000,
    0x110003000], [], [0x2000001000000, 0x300103000], [0x2000001000000, 0x40103000]]]

/-- The algebra $66_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra66 : Representable (ComplexAlgebra ra66) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xf2104a26c5041041, 0x10c9250da0824109])
    ra66Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
