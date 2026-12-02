/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0078
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $78_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra78`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra78 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra78)⟩⟧ 0x10fd250fa18a4519f3124a37c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $78_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra78Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x1101110000000, 0x10101001], [0x2103401000000, 0x40103001],
    [0x2103021000000, 0x40103001], [0x2100421000000, 0x40103001], [], [0x2001111000000,
    0x40403003], [0x202222000000, 0x20202002], [], [], [], [0x2201111000000, 0x40403000], [],
    [], [0x4404444000000, 0x40400004], [], [0x2201111000000, 0x40003003], [], [0x3303333000000,
    0x303003], []],
   [[], [], [], [], [], [], [0x111100010000000, 0x11001010], [0x222200001000000, 0x44003030],
    [], [], [], [0x342000021000000, 0x42003020], [0x220200011000000, 0x44003030],
    [0x302100021000000, 0x42003020], [0x42100021000000, 0x42003020], [], [], [0x222200011000000,
    0x44003000], [], [0x444400044000000, 0x44000040], [], [], [0x222200011000000, 0x40003030],
    [0x333300033000000, 0x3003030], []],
   [[], [], [], [], [], [], [0x11000100000000, 0x10001111], [], [0x22000001000000, 0x40003333],
    [], [], [], [0x20000202000000, 0x20002222], [0x2000101000000, 0x40003333], [], [],
    [0x42000401000000, 0x40003420], [0x42000401000000, 0x40003401], [0x22000101000000,
    0x40003033], [0x42000401000000, 0x40000421], [], [], [], [0x22000101000000, 0x3333], []],
   [[], [], [], [], [], [], [0x101001000000000, 0x111101000], [], [], [0x202000001000000,
    0x444403000], [], [], [0x200002002000000, 0x222202000], [], [0x2001001000000, 0x444403000],
    [], [], [], [], [0x202001001000000, 0x444400000], [], [0x302003001000000, 0x342003000],
    [0x302003001000000, 0x340103000], [0x302003001000000, 0x302103000], [0x202001001000000,
    0x44403000]]]

/-- The algebra $78_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra78 : Representable (ComplexAlgebra ra78) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xf3124a37c5041041, 0x10fd250fa18a4519])
    ra78Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
