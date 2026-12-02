/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0053
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $53_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra53`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra53 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra53)⟩⟧ 0x18c9050ce0824109b2104226c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $53_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra53Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x10001000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x30000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x2001100000000, 0x100001], [], [0x2003001000000, 0x100001],
    [0x2000301000000, 0x100001], [], [], [0x2202000000, 0x200002], [], [], [], [0x2001101000000,
    0x300000], [], [], [], [], [0x2001101000000, 0x3], [], [], []],
   [[], [], [], [], [], [], [], [0x220200000000000, 0x1000010], [], [], [], [0x110000020000000,
    0x2000020], [], [0x300100020000000, 0x2000020], [0x30100020000000, 0x2000020], [], [],
    [0x220200010000000, 0x3000000], [], [], [], [], [0x220200010000000, 0x30], [], []],
   [[], [], [], [], [], [], [0x2000000000000, 0x110001100], [], [], [], [], [], [0x2000000,
    0x220002200], [], [], [], [], [], [0x2000001000000, 0x330003000], [0x2000001000000,
    0x330000300], [], [], [], [0x2000001000000, 0x300003300], [0x2000001000000, 0x30003300]],
   [[], [], [], [], [], [], [0x2000000000000, 0x110001100], [], [], [], [], [], [0x2000000,
    0x220002200], [], [], [], [], [], [0x2000001000000, 0x330003000], [0x2000001000000,
    0x330000300], [], [], [], [0x2000001000000, 0x300003300], [0x2000001000000, 0x30003300]]]

/-- The algebra $53_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra53 : Representable (ComplexAlgebra ra53) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xb2104226c5041041, 0x18c9050ce0824109])
    ra53Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
