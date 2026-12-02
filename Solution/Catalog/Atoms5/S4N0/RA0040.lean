/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0040
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $40_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra40`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra40 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra40)⟩⟧ 0x1f8421083d0a441051120a13c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $40_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra40Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x400000100], [], [], [], [], [], [0x1000000,
    0x400000300], [], [], [], [], [], [0x3000001000000, 0x400000000], [], [], [], [], [],
    [0x4000004000000, 0x400]],
   [[], [], [], [], [], [], [0x100110000000, 0x400000101], [0x100301000000, 0x400000301],
    [0x100031000000, 0x400000101], [], [], [0x111000000, 0x400000303], [], [], [], [],
    [0x300111000000, 0x400000100], [], [0x300131000000, 0x400000001], [], [], [], [], [],
    [0x400444000000, 0x404]],
   [[], [], [], [], [], [], [0x1000000000000, 0x400000100], [], [], [], [], [], [0x1000000,
    0x400000300], [], [], [], [], [], [0x3000001000000, 0x400000000], [], [], [], [], [],
    [0x4000004000000, 0x400]],
   [[], [], [], [], [], [], [0x10000100000000, 0x400000111], [], [0x10000001000000,
    0x400000131], [], [], [], [], [0x101000000, 0x400000333], [], [], [0x30000101000000,
    0x400000110], [0x30000301000000, 0x400000301], [0x30000101000000, 0x400000031], [], [], [],
    [], [], [0x40000404000000, 0x444]],
   [[], [], [], [], [], [], [], [], [], [0x100000000000000, 0x444401000], [], [], [], [],
    [0x1000000000, 0x444403000], [], [], [], [], [0x300001000000000, 0x444400000], [],
    [0x400004000000000, 0x411004000], [0x400004000000000, 0x430104000], [0x400004000000000,
    0x403104000], [0x400004000000000, 0x44404000]]]

/-- The algebra $40_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra40 : Representable (ComplexAlgebra ra40) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x51120a13c5041041, 0x1f8421083d0a4410])
    ra40Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
