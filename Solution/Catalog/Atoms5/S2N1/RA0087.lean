/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0087
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $87_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra87`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra87 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra87)⟩⟧ 0x23c31038918441051131811c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $87_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra87Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x30003000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000003000000, 0x10000000], [], [], [],
    [0x3000003000000, 0x1000], []],
   [[], [], [], [], [], [], [0x100010000000, 0x330003300], [0x100001000000, 0x340003400], [],
    [], [], [0x11000000, 0x440003300], [], [], [], [], [], [], [0x400033000000, 0x110001000],
    [0x400043000000, 0x110000100], [], [], [], [0x300033000000, 0x100001100], [0x300043000000,
    0x10001100]],
   [[], [], [], [], [], [], [0x1000000000000, 0x30003000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000003000000, 0x10000000], [], [], [],
    [0x3000003000000, 0x1000], []],
   [[], [], [], [], [], [], [], [], [0x10001000000000, 0x300033], [0x10000100000000, 0x300043],
    [], [], [], [0x1100000000, 0x400033], [], [], [0x40003300000000, 0x100010],
    [0x40003400000000, 0x100001], [], [], [], [0x30003300000000, 0x11], [], [], []],
   [[], [], [], [], [], [], [], [], [0x100001000000000, 0x3300003], [0x100000100000000,
    0x4300003], [], [], [], [], [0x1100000000, 0x4400003], [], [0x400003300000000, 0x1100000],
    [], [], [], [], [0x300003300000000, 0x1000001], [0x300003400000000, 0x100001], [], []]]

/-- The algebra $87_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra87 : Representable (ComplexAlgebra ra87) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x51131811c5041041, 0x23c310389184410])
    ra87Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
