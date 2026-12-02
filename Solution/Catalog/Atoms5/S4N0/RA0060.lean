/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0060
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $60_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra60`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra60 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra60)⟩⟧ 0x1f8421083d8a4418f3120a33c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $60_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra60Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x400000100], [], [], [], [], [], [0x1000000,
    0x400000300], [], [], [], [], [], [0x2000001000000, 0x400000000], [], [], [], [], [],
    [0x4000004000000, 0x400]],
   [[], [], [], [], [], [], [0x1100110000000, 0x400000101], [0x2100301000000, 0x400000301],
    [0x2100021000000, 0x400000301], [], [], [0x2000111000000, 0x400000303], [0x200222000000,
    0x400000202], [], [], [], [0x2200111000000, 0x400000300], [], [0x3300333000000,
    0x400000003], [], [], [], [], [], [0x4400444000000, 0x404]],
   [[], [], [], [], [], [], [0x11100010000000, 0x400000110], [0x22200001000000, 0x400000330],
    [], [], [], [0x32000021000000, 0x400000320], [0x20200011000000, 0x400000330],
    [0x2100021000000, 0x400000320], [], [], [], [0x22200011000000, 0x400000300],
    [0x33300033000000, 0x400000030], [], [], [], [], [], [0x44400044000000, 0x440]],
   [[], [], [], [], [], [], [0x11000100000000, 0x400000111], [], [0x22000001000000,
    0x400000333], [], [], [], [0x20000202000000, 0x400000222], [0x2000101000000, 0x400000333],
    [], [], [0x32000301000000, 0x400000320], [0x32000301000000, 0x400000301], [0x22000101000000,
    0x400000033], [], [], [], [], [], [0x44000404000000, 0x444]],
   [[], [], [], [], [], [], [], [], [], [0x100000000000000, 0x444401000], [], [], [], [],
    [0x1000000000, 0x444403000], [], [], [], [], [0x200001000000000, 0x444400000], [],
    [0x400004000000000, 0x411004000], [0x400004000000000, 0x430104000], [0x400004000000000,
    0x402104000], [0x400004000000000, 0x44404000]]]

/-- The algebra $60_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra60 : Representable (ComplexAlgebra ra60) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xf3120a33c5041041, 0x1f8421083d8a4418])
    ra60Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
