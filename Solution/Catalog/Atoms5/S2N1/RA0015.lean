/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0015
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $15_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra15`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra15 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra15)⟩⟧ 0x10fc210fa108441073120831c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $15_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra15Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x40003000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000004000000, 0x40000000], [], [], [],
    [0x3000003000000, 0x3000], []],
   [[], [], [], [], [], [], [0x1100010000000, 0x40003000], [0x1100001000000, 0x40003000], [],
    [], [], [0x1000011000000, 0x40003000], [0x100011000000, 0x40003000], [], [], [], [], [], [],
    [0x4400044000000, 0x40000000], [], [], [], [0x3300033000000, 0x3000], []],
   [[], [], [], [], [], [], [0x1100010000000, 0x40003000], [0x1100001000000, 0x40003000], [],
    [], [], [0x1000011000000, 0x40003000], [0x100011000000, 0x40003000], [], [], [], [], [], [],
    [0x4400044000000, 0x40000000], [], [], [], [0x3300033000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x10000000000000, 0x40003333], [], [], [], [],
    [0x100000000, 0x40003333], [], [], [0x40000400000000, 0x40003410], [0x40000400000000,
    0x40003401], [0x40000400000000, 0x40003033], [0x40000400000000, 0x40000444], [], [], [],
    [0x30000300000000, 0x3333], []],
   [[], [], [], [], [], [], [], [], [], [0x100000000000000, 0x444403000], [], [], [], [],
    [0x1000000000, 0x444403000], [], [], [], [], [0x400004000000000, 0x444400000], [],
    [0x300003000000000, 0x341003000], [0x300003000000000, 0x340103000], [0x300003000000000,
    0x303303000], [0x300003000000000, 0x44403000]]]

/-- The algebra $15_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra15 : Representable (ComplexAlgebra ra15) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x73120831c5041041, 0x10fc210fa1084410])
    ra15Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
