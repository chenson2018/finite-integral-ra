/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0029
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $29_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra29`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra29 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra29)⟩⟧ 0x82c0502c102441051104217c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $29_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra29Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x30000000], [], [], [],
    [0x3000001000000, 0x4000], []],
   [[], [], [], [], [], [], [0x101110000000, 0x100001], [0x103401000000, 0x100001],
    [0x104031000000, 0x100001], [0x100341000000, 0x100001], [], [0x1111000000, 0x400003], [],
    [], [], [], [0x401111000000, 0x300000], [], [], [], [], [0x301111000000, 0x4], [], [], []],
   [[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000001000000, 0x30000000], [], [], [],
    [0x3000001000000, 0x4000], []],
   [[], [], [], [], [], [], [0x10000000000000, 0x100000010], [], [], [], [], [], [], [0x1000000,
    0x400000030], [], [], [], [0x40000001000000, 0x300000000], [], [], [], [], [], [],
    [0x30000001000000, 0x40]],
   [[], [], [], [], [], [], [0x100000000000000, 0x1000100], [], [], [], [], [], [], [],
    [0x1000000, 0x4000300], [], [], [], [0x400000001000000, 0x3000000], [], [], [],
    [0x300000001000000, 0x400], [], []]]

/-- The algebra $29_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra29 : Representable (ComplexAlgebra ra29) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x51104217c5041041, 0x82c0502c1024410])
    ra29Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
