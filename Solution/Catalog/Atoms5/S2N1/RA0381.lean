/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0381
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $381_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra381`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra381 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra381)⟩⟧ 0x1eff3d0ffbda47b9d8135e46c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $381_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra381Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x3000000000000, 0x30003000], [], [], [], [], [], [0x4000000,
    0x30003000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x300001100000000, 0x330103333], [], [0x300001001000000,
    0x330103333], [0x300000101000000, 0x330103331], [], [], [], [], [0x4404000000, 0x340103423],
    [], [0x200001101000000, 0x440403330], [0x200003104000000, 0x440403304], [0x200001101000000,
    0x440403033], [0x200001101000000, 0x440400333], [], [0x200001101000000, 0x440003333], [],
    [0x200001101000000, 0x400403333], [0x200001101000000, 0x40403333]],
   [[], [], [], [], [], [], [], [], [0x333000000000000, 0x343103420], [], [], [],
    [0x220000400000000, 0x444403420], [0x202000400000000, 0x442403420], [0x22000400000000,
    0x444403420], [], [], [0x222000100000000, 0x444403300], [0x222000100000000, 0x444403030],
    [0x222000100000000, 0x444400330], [], [0x233000100000000, 0x443003330], [0x222000100000000,
    0x440403330], [0x222000100000000, 0x404403330], [0x222000100000000, 0x44403330]],
   [[], [], [], [], [], [], [0x333001130000000, 0x333103333], [0x333003104000000, 0x333403334],
    [0x333001011000000, 0x333103333], [0x333000131000000, 0x333103331], [], [],
    [0x220004444000000, 0x444403424], [0x202004444000000, 0x442403423], [0x22004444000000,
    0x444403423], [], [0x233001131000000, 0x443403330], [0x222003424000000, 0x444403404],
    [0x222001111000000, 0x444403033], [0x222003421000000, 0x444400423], [], [0x233001131000000,
    0x443003333], [0x222003134000000, 0x440403334], [0x222001111000000, 0x404403333],
    [0x222001131000000, 0x44403333]],
   [[], [], [], [], [], [], [0x333301100000000, 0x333103333], [], [0x333301001000000,
    0x333103333], [0x333300101000000, 0x333103331], [], [0x233004404000000, 0x443403333],
    [0x220404404000000, 0x444403424], [0x202304404000000, 0x442403423], [0x22204404000000,
    0x444403423], [], [0x233301101000000, 0x443403330], [0x222403104000000, 0x444403304],
    [0x222301101000000, 0x444403033], [0x222201101000000, 0x444400333], [], [0x333101101000000,
    0x333003333], [0x222403104000000, 0x440403334], [0x332101101000000, 0x303103333],
    [0x332101101000000, 0x43103333]]]

/-- The algebra $381_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra381 : Representable (ComplexAlgebra ra381) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xd8135e46c5041041, 0x1eff3d0ffbda47b9])
    ra381Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
