/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0387
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $387_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra387`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra387 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra387)⟩⟧ 0x16ff3d0fbbda47b9fa135e66c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $387_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra387Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x40002000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x202001100000000, 0x440403333], [], [0x302001001000000,
    0x340103333], [0x302000401000000, 0x340103421], [], [], [0x200002202000000, 0x220202222],
    [], [0x2002202000000, 0x220202222], [], [0x202001101000000, 0x440403330],
    [0x202002202000000, 0x220202202], [0x202002204000000, 0x220402024], [0x202004401000000,
    0x440400424], [], [0x202001101000000, 0x440003333], [], [0x302001101000000, 0x300103333],
    [0x202004404000000, 0x20202222]],
   [[], [], [], [], [], [], [], [0x222200100000000, 0x444403330], [0x333300010000000,
    0x333103330], [], [], [0x242000420000000, 0x242402420], [0x220200220000000, 0x222202220],
    [0x202400220000000, 0x222402220], [0x22200220000000, 0x222202220], [], [],
    [0x222200110000000, 0x444403300], [0x222400220000000, 0x222402020], [0x222200220000000,
    0x222200220], [], [0x333100130000000, 0x333003330], [0x222200110000000, 0x440403330],
    [0x333300110000000, 0x303103330], [0x222200440000000, 0x22202220]],
   [[], [], [], [], [], [], [0x333001130000000, 0x33103333], [0x222004404000000, 0x44402222],
    [0x222001011000000, 0x44403333], [0x222000444000000, 0x44402222], [], [],
    [0x220002222000000, 0x22202222], [0x202002224000000, 0x22402224], [0x22002222000000,
    0x22202222], [], [0x342003421000000, 0x42103420], [0x222002222000000, 0x22202202],
    [0x222001111000000, 0x44403033], [0x342003421000000, 0x42100421], [], [0x333001131000000,
    0x33003333], [0x222004444000000, 0x20202222], [0x222001111000000, 0x4403333], []],
   [[], [], [], [], [], [], [0x333301100000000, 0x333103033], [], [0x333301001000000,
    0x333103033], [0x222200101000000, 0x444403033], [], [0x242002404000000, 0x242402024],
    [0x220202202000000, 0x222202022], [0x202402204000000, 0x222402024], [0x22202202000000,
    0x222202022], [], [0x242402404000000, 0x242402020], [0x222202202000000, 0x222202002], [],
    [0x222201101000000, 0x444400033], [], [0x333301101000000, 0x333003033], [0x222204404000000,
    0x220202022], [0x333301101000000, 0x303103033], [0x222201101000000, 0x44403033]]]

/-- The algebra $387_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra387 : Representable (ComplexAlgebra ra387) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xfa135e66c5041041, 0x16ff3d0fbbda47b9])
    ra387Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
