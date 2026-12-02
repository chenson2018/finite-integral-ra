/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0370
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $370_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra370`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra370 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra370)⟩⟧ 0x1efb3d0dfbda47a9fa135e66c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $370_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra370Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x40002000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x202001100000000, 0x440403333], [], [0x202001001000000,
    0x440403333], [0x202000101000000, 0x440403333], [], [], [0x200002202000000, 0x220202222],
    [], [0x2002202000000, 0x220202222], [], [0x202001101000000, 0x440403330],
    [0x202002202000000, 0x220202202], [0x202001101000000, 0x440403033], [0x202001101000000,
    0x440400333], [], [0x202001101000000, 0x440003333], [], [0x202001101000000, 0x400403333],
    [0x202001101000000, 0x40403333]],
   [[], [], [], [], [], [], [], [0x222200100000000, 0x444400330], [0x333300010000000,
    0x111100330], [], [], [0x242000420000000, 0x242400420], [0x220200220000000, 0x222200220],
    [0x302100420000000, 0x342100420], [0x22200220000000, 0x222200220], [], [],
    [0x222200110000000, 0x444400300], [0x333300110000000, 0x111100030], [], [],
    [0x313100130000000, 0x313000130], [0x222200110000000, 0x440400330], [0x333300110000000,
    0x101100330], [0x313100130000000, 0x13100130]],
   [[], [], [], [], [], [], [0x303001130000000, 0x113103333], [0x202004404000000, 0x444402222],
    [0x202001011000000, 0x444403333], [0x303000131000000, 0x313103131], [], [],
    [0x200002222000000, 0x222202222], [], [0x2002222000000, 0x222202222], [],
    [0x302003421000000, 0x342103420], [0x202002222000000, 0x222202202], [0x202001111000000,
    0x444403033], [0x302003421000000, 0x342100421], [], [0x303001131000000, 0x113003333],
    [0x202004444000000, 0x440402222], [0x202001111000000, 0x404403333], [0x303001131000000,
    0x13103333]],
   [[], [], [], [], [], [], [0x333301100000000, 0x110103333], [], [0x333301001000000,
    0x110103333], [0x222200101000000, 0x440403333], [], [0x242002404000000, 0x240402424],
    [0x220202202000000, 0x220202222], [0x202402404000000, 0x240402424], [0x22202202000000,
    0x220202222], [], [0x333301101000000, 0x110103330], [0x222202202000000, 0x220202202],
    [0x333301101000000, 0x110103033], [0x222201101000000, 0x440400333], [], [0x333301101000000,
    0x110003333], [], [0x333301101000000, 0x100103333], [0x222201101000000, 0x40403333]]]

/-- The algebra $370_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra370 : Representable (ComplexAlgebra ra370) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xfa135e66c5041041, 0x1efb3d0dfbda47a9])
    ra370Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
