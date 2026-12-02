/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0227
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $227_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra227`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra227 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra227)⟩⟧ 0x10c90d0ca0c241899810464645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $227_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra227Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x3000000000000, 0x10001000], [], [], [], [], [], [0x4000000,
    0x10002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x1000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x300003000000000, 0x100011], [0x300000400000000,
    0x100021], [], [], [], [], [0x4400000000, 0x100022], [], [0x200001100000000, 0x400030],
    [0x200002100000000, 0x400004], [], [], [], [0x100001100000000, 0x33], [], [], []],
   [[], [], [], [], [], [], [], [], [0x330000000000000, 0x1100010], [], [], [], [],
    [0x300000400000000, 0x1100020], [0x40000400000000, 0x2100020], [], [], [0x220000100000000,
    0x4400000], [], [], [], [0x110000100000000, 0x3000030], [0x210000100000000, 0x400030], [],
    []],
   [[], [], [], [], [], [], [0x3000030000000, 0x10001100], [0x3000004000000, 0x10002100], [],
    [], [], [], [0x44000000, 0x10002200], [], [], [], [], [], [0x2000011000000, 0x40003000],
    [0x2000021000000, 0x40000400], [], [], [], [0x1000011000000, 0x3300], []],
   [[], [], [], [], [], [], [0x3300000000000, 0x110001000], [], [], [], [], [0x3000004000000,
    0x110002000], [0x400004000000, 0x210002000], [], [], [], [], [], [], [0x2200001000000,
    0x440000000], [], [], [], [0x1100001000000, 0x300003000], [0x2100001000000, 0x40003000]]]

/-- The algebra $227_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra227 : Representable (ComplexAlgebra ra227) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x9810464645041041, 0x10c90d0ca0c24189])
    ra227Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
