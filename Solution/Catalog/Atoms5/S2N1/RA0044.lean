/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0044
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $44_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra44`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra44 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra44)⟩⟧ 0x10c9050ca0824109b210422645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $44_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra44Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x10001000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x2003000000000, 0x100001], [0x2000400000000, 0x100001],
    [], [], [0x2200000000, 0x200002], [], [], [], [0x2001100000000, 0x400000], [], [], [], [],
    [0x2001100000000, 0x3], [], [], []],
   [[], [], [], [], [], [], [], [0x220200000000000, 0x1000010], [], [], [], [0x110000020000000,
    0x2000020], [], [0x300100020000000, 0x2000020], [0x40100020000000, 0x2000020], [], [],
    [0x220200010000000, 0x4000000], [], [], [], [], [0x220200010000000, 0x30], [], []],
   [[], [], [], [], [], [], [0x2000000000000, 0x10001100], [], [], [], [], [], [0x2000000,
    0x20002200], [], [], [], [], [], [0x2000001000000, 0x40003000], [0x2000001000000,
    0x40000400], [], [], [], [0x2000001000000, 0x3300], []],
   [[], [], [], [], [], [], [0x2000000000000, 0x110001000], [], [], [], [], [], [0x2000000,
    0x220002000], [], [], [], [], [], [], [0x2000001000000, 0x440000000], [], [], [],
    [0x2000001000000, 0x300003000], [0x2000001000000, 0x40003000]]]

/-- The algebra $44_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra44 : Representable (ComplexAlgebra ra44) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xb210422645041041, 0x10c9050ca0824109])
    ra44Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
