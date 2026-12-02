/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0021
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $21_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra21`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra21 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra21)⟩⟧ 0x18fc210fe108441073120831c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $21_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra21Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x40003000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x4000004000000, 0x30000000], [], [], [],
    [0x3000003000000, 0x3000], []],
   [[], [], [], [], [], [], [0x1100010000000, 0x40003000], [0x1100001000000, 0x40003000], [],
    [], [], [0x1000011000000, 0x40003000], [0x100011000000, 0x40003000], [], [], [], [], [], [],
    [0x4400044000000, 0x30000000], [], [], [], [0x3300033000000, 0x3000], []],
   [[], [], [], [], [], [], [0x1100010000000, 0x40003000], [0x1100001000000, 0x40003000], [],
    [], [], [0x1000011000000, 0x40003000], [0x100011000000, 0x40003000], [], [], [], [], [], [],
    [0x4400044000000, 0x30000000], [], [], [], [0x3300033000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x10000000000000, 0x440003333], [], [], [], [],
    [0x100000000, 0x440003333], [], [], [0x40000400000000, 0x340003410], [0x40000400000000,
    0x340003401], [0x40000400000000, 0x330003033], [0x40000400000000, 0x330000344], [], [], [],
    [0x30000300000000, 0x300003333], [0x30000300000000, 0x30003344]],
   [[], [], [], [], [], [], [], [], [], [0x100000000000000, 0x444403300], [], [], [], [],
    [0x1000000000, 0x444403300], [], [], [], [0x400004000000000, 0x333303000],
    [0x400004000000000, 0x334400300], [], [0x300003000000000, 0x341003400], [0x300003000000000,
    0x340103400], [0x300003000000000, 0x303303300], [0x300003000000000, 0x34403300]]]

/-- The algebra $21_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra21 : Representable (ComplexAlgebra ra21) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x73120831c5041041, 0x18fc210fe1084410])
    ra21Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
