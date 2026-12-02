/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0366
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $366_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra366`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra366 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra366)⟩⟧ 0x16fb3d0dbbda47a9fa135e66c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $366_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra366Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x40002000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x202001100000000, 0x440403333], [], [0x302001001000000,
    0x140103333], [0x302000101000000, 0x340103131], [], [], [0x200002202000000, 0x220202222],
    [], [0x2002202000000, 0x220202222], [], [0x202001101000000, 0x440403330],
    [0x202002202000000, 0x220202202], [0x302001101000000, 0x140103033], [0x202002202000000,
    0x220200222], [], [0x202001101000000, 0x440003333], [], [0x302001101000000, 0x100103333],
    [0x302003101000000, 0x40103131]],
   [[], [], [], [], [], [], [], [0x222200100000000, 0x444400330], [0x333300010000000,
    0x111100330], [], [], [0x242000420000000, 0x242400420], [0x220200220000000, 0x222200220],
    [0x302100420000000, 0x342100420], [0x22200220000000, 0x222200220], [], [],
    [0x222200110000000, 0x444400300], [0x333300110000000, 0x111100030], [], [],
    [0x313100130000000, 0x313000130], [0x222200110000000, 0x440400330], [0x333300110000000,
    0x101100330], [0x313100130000000, 0x13100130]],
   [[], [], [], [], [], [], [0x303001130000000, 0x13103333], [0x202004404000000, 0x44402222],
    [0x202001011000000, 0x44403333], [0x303000131000000, 0x13103131], [], [],
    [0x200002222000000, 0x22202222], [], [0x2002222000000, 0x22202222], [], [0x302003421000000,
    0x42103420], [0x202002222000000, 0x22202202], [0x202001111000000, 0x44403033],
    [0x302003421000000, 0x42100421], [], [0x303001131000000, 0x13003333], [0x202004444000000,
    0x40402222], [0x202001111000000, 0x4403333], []],
   [[], [], [], [], [], [], [0x333301100000000, 0x110103033], [], [0x333301001000000,
    0x110103033], [0x222200101000000, 0x440403033], [], [0x242002404000000, 0x240402024],
    [0x220202202000000, 0x220202022], [0x202402404000000, 0x240402024], [0x22202202000000,
    0x220202022], [], [0x333301101000000, 0x110103030], [0x222202202000000, 0x220202002], [],
    [0x222201101000000, 0x440400033], [], [0x333301101000000, 0x110003033], [],
    [0x333301101000000, 0x100103033], [0x222201101000000, 0x40403033]]]

/-- The algebra $366_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra366 : Representable (ComplexAlgebra ra366) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xfa135e66c5041041, 0x16fb3d0dbbda47a9])
    ra366Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
