/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0394
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $394_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra394`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra394 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra394)⟩⟧ 0x1eff3d0ffbda47b9fa135e6645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $394_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra394Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x40002000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x202003000000000, 0x440403423], [0x202000300000000,
    0x440403333], [], [], [0x200002200000000, 0x220202222], [], [0x2002200000000, 0x220202222],
    [], [0x202001100000000, 0x440403330], [0x202003100000000, 0x440403304], [0x202001100000000,
    0x440403033], [0x202001100000000, 0x440400333], [], [0x202001100000000, 0x440003333], [],
    [0x202001100000000, 0x400403333], [0x202001100000000, 0x40403333]],
   [[], [], [], [], [], [], [], [0x222200300000000, 0x444403330], [0x333300030000000,
    0x333103330], [], [], [0x242000420000000, 0x242402420], [0x220200220000000, 0x222202220],
    [0x302300220000000, 0x442402220], [0x22200220000000, 0x222202220], [], [],
    [0x222200110000000, 0x444403300], [0x333300110000000, 0x333303030], [0x222200220000000,
    0x222200220], [], [0x333300130000000, 0x333003330], [0x222200110000000, 0x440403330],
    [0x333300110000000, 0x303303330], [0x333100130000000, 0x33303330]],
   [[], [], [], [], [], [], [0x333003330000000, 0x333303333], [0x222003304000000, 0x444403334],
    [0x222003033000000, 0x444403333], [0x222000333000000, 0x444403333], [], [],
    [0x220002222000000, 0x222202222], [0x202002224000000, 0x222402224], [0x22002222000000,
    0x222202222], [], [0x242002423000000, 0x442404420], [0x222002222000000, 0x222202202],
    [0x222001111000000, 0x444403033], [0x222003421000000, 0x442400423], [], [0x333001133000000,
    0x333003333], [0x222003134000000, 0x440403334], [0x222001111000000, 0x404403333],
    [0x222001131000000, 0x44403333]],
   [[], [], [], [], [], [], [0x333303300000000, 0x333303333], [], [0x333303003000000,
    0x333103331], [0x222200303000000, 0x444403333], [], [0x242002404000000, 0x242402424],
    [0x220202202000000, 0x222202222], [0x302302204000000, 0x442402224], [0x22202202000000,
    0x222202222], [], [0x333301103000000, 0x333303330], [0x222202202000000, 0x222202202],
    [0x333301101000000, 0x333303033], [0x222201101000000, 0x444400333], [], [0x333301103000000,
    0x333003333], [0x222203104000000, 0x440403334], [0x333301101000000, 0x303303333],
    [0x222201101000000, 0x44403333]]]

/-- The algebra $394_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra394 : Representable (ComplexAlgebra ra394) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xfa135e6645041041, 0x1eff3d0ffbda47b9])
    ra394Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
