/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0379
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $379_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra379`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra379 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra379)⟩⟧ 0x1eff3d0ffbda47b998135e4645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $379_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra379Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x3000000000000, 0x30003000], [], [], [], [], [], [0x4000000,
    0x30003000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x1000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x300003000000000, 0x330103311], [0x300000300000000,
    0x330103331], [], [], [], [], [0x4400000000, 0x440204422], [], [0x200001100000000,
    0x440403330], [0x200003100000000, 0x440403304], [0x200001100000000, 0x440403033],
    [0x200001100000000, 0x440400333], [], [0x100001100000000, 0x330003333], [],
    [0x100001100000000, 0x300303333], [0x100001100000000, 0x30303333]],
   [[], [], [], [], [], [], [], [], [0x330000000000000, 0x331103310], [], [], [], [],
    [0x300000400000000, 0x342103420], [0x30000400000000, 0x343103420], [], [],
    [0x220000100000000, 0x444403300], [0x220000100000000, 0x444403030], [0x220000100000000,
    0x444400330], [], [0x110000100000000, 0x333003330], [0x310000100000000, 0x330403330],
    [0x110000100000000, 0x303303330], [0x110000100000000, 0x33303330]],
   [[], [], [], [], [], [], [0x333003330000000, 0x333303333], [0x333003304000000, 0x333403334],
    [0x333003033000000, 0x331103311], [0x333000333000000, 0x333103331], [], [],
    [0x330004444000000, 0x333403334], [0x303004444000000, 0x342103423], [0x33004444000000,
    0x443304422], [], [0x233001133000000, 0x443403330], [0x223003134000000, 0x444403304],
    [0x222001111000000, 0x444403033], [0x222003321000000, 0x444400433], [], [0x113001133000000,
    0x333003333], [0x313003134000000, 0x330403334], [0x111001111000000, 0x303303333],
    [0x222001131000000, 0x44403333]],
   [[], [], [], [], [], [], [0x333303300000000, 0x333303333], [], [0x333303003000000,
    0x331103311], [0x333300303000000, 0x333103331], [], [0x333004404000000, 0x333303333],
    [0x330404404000000, 0x333403334], [0x303304404000000, 0x342103423], [0x33304404000000,
    0x443304422], [], [0x233301103000000, 0x443403330], [0x223403104000000, 0x444403304],
    [0x222301101000000, 0x444403033], [0x222201101000000, 0x444400333], [], [0x113301103000000,
    0x333003333], [0x313403104000000, 0x330403334], [0x111101101000000, 0x303303333],
    [0x332101101000000, 0x43303333]]]

/-- The algebra $379_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra379 : Representable (ComplexAlgebra ra379) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x98135e4645041041, 0x1eff3d0ffbda47b9])
    ra379Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
