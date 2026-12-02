/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0386
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $386_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra386`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra386 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra386)⟩⟧ 0x16ff3d0fbbda47b9fa135e6645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $386_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra386Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x40002000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x302003000000000, 0x340103421], [0x202000400000000,
    0x440402222], [], [], [0x200002200000000, 0x220202222], [], [0x2002200000000, 0x220202222],
    [], [0x202001100000000, 0x440403330], [0x202002200000000, 0x220202202], [0x202002200000000,
    0x220402024], [0x202002200000000, 0x220200222], [], [0x202001100000000, 0x440003333], [],
    [0x302001100000000, 0x300303333], [0x202004400000000, 0x20202222]],
   [[], [], [], [], [], [], [], [0x222200400000000, 0x444402220], [0x333300030000000,
    0x333103330], [], [], [0x242000420000000, 0x242402420], [0x220200220000000, 0x222202220],
    [0x202400220000000, 0x222402220], [0x22200220000000, 0x222202220], [], [],
    [0x222200110000000, 0x444403300], [0x222400220000000, 0x222402020], [0x222200220000000,
    0x222200220], [], [0x333300130000000, 0x333003330], [0x222200110000000, 0x440403330],
    [0x333300110000000, 0x303303330], [0x222200440000000, 0x22202220]],
   [[], [], [], [], [], [], [0x333003330000000, 0x33303333], [0x222004404000000, 0x44402222],
    [0x333003033000000, 0x33103331], [0x222000444000000, 0x44402222], [], [],
    [0x220002222000000, 0x22202222], [0x202002224000000, 0x22402224], [0x22002222000000,
    0x22202222], [], [0x242002424000000, 0x42402420], [0x222002222000000, 0x22202202],
    [0x222001111000000, 0x44403033], [0x342003421000000, 0x42100421], [], [0x333001133000000,
    0x33003333], [0x222004444000000, 0x20202222], [0x222001111000000, 0x4403333], []],
   [[], [], [], [], [], [], [0x333303300000000, 0x333303033], [], [0x333303003000000,
    0x333103031], [0x222200404000000, 0x444402022], [], [0x242002404000000, 0x242402024],
    [0x220202202000000, 0x222202022], [0x202402204000000, 0x222402024], [0x22202202000000,
    0x222202022], [], [0x242402404000000, 0x242402020], [0x222202202000000, 0x222202002], [],
    [0x222201101000000, 0x444400033], [], [0x333301103000000, 0x333003033], [0x222204404000000,
    0x220202022], [0x333301101000000, 0x303303033], [0x222201101000000, 0x44403033]]]

/-- The algebra $386_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra386 : Representable (ComplexAlgebra ra386) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xfa135e6645041041, 0x16ff3d0fbbda47b9])
    ra386Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
