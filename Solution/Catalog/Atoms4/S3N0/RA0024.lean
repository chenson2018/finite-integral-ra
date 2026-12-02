/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0024
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $24_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra24`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra24 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra24)⟩⟧ 0xfca8cf64a6f28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $24_{65}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra24Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [0x1000010000000000], [], [], [], [], [0x3000000000100000], [], [], [],
    [], [0x20000100000]],
   [[], [], [], [], [], [0x1010011011000000], [0x3010021030100000], [0x3010021002100000], [],
    [0x3030020011100000], [0x2020002022200000], [], [], [0x3000022011100000], [],
    [0x30033033300000]],
   [[], [], [], [], [], [0x1100111001000000], [0x3300222000100000], [], [],
    [0x3200320002100000], [0x3300202001100000], [0x3200021002100000], [], [],
    [0x3000222001100000], [0x300333003300000]],
   [[], [], [], [], [], [0x1110110010000000], [], [0x3330220000100000], [], [],
    [0x2220200020200000], [0x3330020010100000], [], [0x3200320030100000], [0x3010320030100000],
    [0x330220010100000]]]

/-- The algebra $24_{65}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra24 : Representable (ComplexAlgebra ra24) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3]
    (FastRef.words [0xfca8cf64a6f28421])
    ra24Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S3N0
