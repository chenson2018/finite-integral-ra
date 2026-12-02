/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0408
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $408_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra408`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra408 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra408)⟩⟧ 0x10c98d0ca0c6418d9c10c6c645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $408_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra408Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x3000000000000, 0x10001000], [], [], [], [], [], [0x3000000,
    0x10001000], [], [], [], [], [], [], [0x1000001000000, 0x40000000], [], [], [],
    [0x1000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x330003000000000, 0x1100011], [0x340000400000000,
    0x1100011], [], [], [], [0x300003300000000, 0x1100011], [0x40003400000000, 0x1100011], [],
    [0x110001100000000, 0x4400030], [0x110001100000000, 0x4400003], [], [], [],
    [0x110001100000000, 0x3000033], [0x110001100000000, 0x300033], [], []],
   [[], [], [], [], [], [], [], [], [0x330003000000000, 0x1100011], [0x340000400000000,
    0x1100011], [], [], [], [0x300003300000000, 0x1100011], [0x40003400000000, 0x1100011], [],
    [0x110001100000000, 0x4400030], [0x110001100000000, 0x4400003], [], [], [],
    [0x110001100000000, 0x3000033], [0x110001100000000, 0x300033], [], []],
   [[], [], [], [], [], [], [0x3300030000000, 0x10001100], [0x3300003000000, 0x10001100], [],
    [], [], [0x3000033000000, 0x10001100], [0x300033000000, 0x10001100], [], [], [], [], [],
    [0x1100011000000, 0x40003000], [0x1100011000000, 0x40000400], [], [], [], [0x1100011000000,
    0x3300], []],
   [[], [], [], [], [], [], [0x3300030000000, 0x110001000], [0x3300003000000, 0x110001000], [],
    [], [], [0x3000033000000, 0x110001000], [0x300033000000, 0x110001000], [], [], [], [], [],
    [], [0x1100011000000, 0x440000000], [], [], [], [0x1100011000000, 0x300003000],
    [0x1100011000000, 0x40003000]]]

/-- The algebra $408_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra408 : Representable (ComplexAlgebra ra408) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x9c10c6c645041041, 0x10c98d0ca0c6418d])
    ra408Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
