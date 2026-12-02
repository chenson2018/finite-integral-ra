/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0018
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $18_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra18`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra18 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra18)⟩⟧ 0x83c2103c108441073120831c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $18_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra18Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x40003000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000004000000, 0x30000000], [], [], [],
    [0x3000003000000, 0x4000], []],
   [[], [], [], [], [], [], [0x1100010000000, 0x40003000], [0x1100001000000, 0x40003000], [],
    [], [], [0x1000011000000, 0x40003000], [0x100011000000, 0x40003000], [], [], [], [], [], [],
    [0x4400044000000, 0x30000000], [], [], [], [0x3300033000000, 0x4000], []],
   [[], [], [], [], [], [], [0x1100010000000, 0x40003000], [0x1100001000000, 0x40003000], [],
    [], [], [0x1000011000000, 0x40003000], [0x100011000000, 0x40003000], [], [], [], [], [], [],
    [0x4400044000000, 0x30000000], [], [], [], [0x3300033000000, 0x4000], []],
   [[], [], [], [], [], [], [], [], [0x10000000000000, 0x400000033], [], [], [], [],
    [0x100000000, 0x400000033], [], [], [0x40000400000000, 0x300000010], [0x40000400000000,
    0x300000001], [], [], [], [], [], [], [0x30000300000000, 0x44]],
   [[], [], [], [], [], [], [], [], [], [0x100000000000000, 0x4400300], [], [], [], [],
    [0x1000000000, 0x4400300], [], [], [], [0x400004000000000, 0x3300000], [], [],
    [0x300003000000000, 0x1000400], [0x300003000000000, 0x100400], [], []]]

/-- The algebra $18_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra18 : Representable (ComplexAlgebra ra18) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x73120831c5041041, 0x83c2103c1084410])
    ra18Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
