/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0016
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $16_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra16`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra16 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra16)⟩⟧ 0x1f8421083d08441072120820c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $16_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra16Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x400000300], [], [], [], [], [], [0x2000000,
    0x400000300], [], [], [], [], [], [0x3000003000000, 0x400000000], [], [], [], [], [],
    [0x4000004000000, 0x400]],
   [[], [], [], [], [], [], [0x2000000000000, 0x400000300], [], [], [], [], [], [0x2000000,
    0x400000300], [], [], [], [], [], [0x3000003000000, 0x400000000], [], [], [], [], [],
    [0x4000004000000, 0x400]],
   [[], [], [], [], [], [], [], [0x2200000000000, 0x400000300], [], [], [], [0x2000020000000,
    0x400000300], [0x200020000000, 0x400000300], [], [], [], [], [], [0x3300030000000,
    0x400000000], [], [], [], [], [], [0x4400040000000, 0x400]],
   [[], [], [], [], [], [], [], [], [0x20000000000000, 0x400000333], [], [], [], [],
    [0x200000000, 0x400000333], [], [], [0x30000300000000, 0x400000320], [0x30000300000000,
    0x400000302], [0x30000300000000, 0x400000033], [], [], [], [], [], [0x40000400000000,
    0x444]],
   [[], [], [], [], [], [], [], [], [], [0x200000000000000, 0x444403000], [], [], [], [],
    [0x2000000000, 0x444403000], [], [], [], [], [0x300003000000000, 0x444400000], [],
    [0x400004000000000, 0x432004000], [0x400004000000000, 0x430204000], [0x400004000000000,
    0x403304000], [0x400004000000000, 0x44404000]]]

/-- The algebra $16_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra16 : Representable (ComplexAlgebra ra16) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x72120820c5041041, 0x1f8421083d084410])
    ra16Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
