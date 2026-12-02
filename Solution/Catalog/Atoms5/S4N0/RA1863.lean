/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1863
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1863_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1863`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1863 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1863)⟩⟧ 0x1dd59d0d75d6459ddd11d6d745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1863_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1863Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x300000400], [], [], [], [], [], [0x1000000,
    0x400000300], [], [], [], [], [], [0x2000001000000, 0x400000000], [], [], [], [], [],
    [0x2000001000000, 0x300]],
   [[], [], [], [], [], [], [], [0x110102200000000, 0x33304044], [0x430104020000000,
    0x32104021], [0x430100320000000, 0x32104021], [], [0x220001110000000, 0x44403033], [],
    [0x300203410000000, 0x41203012], [0x40203410000000, 0x41203012], [], [0x220201110000000,
    0x44403030], [0x110102220000000, 0x33304004], [], [0x210302140000000, 0x14300043], [],
    [0x220201110000000, 0x44003033], [0x110102220000000, 0x30304044], [0x120401230000000,
    0x3401034], []],
   [[], [], [], [], [], [], [0x111002200000000, 0x303300444], [], [0x341003002000000,
    0x301200412], [0x341000402000000, 0x301200412], [], [], [0x220001101000000, 0x404400333],
    [0x402004301000000, 0x402100321], [0x32004301000000, 0x402100321], [], [0x111002202000000,
    0x303300440], [0x222001101000000, 0x404400303], [0x123001204000000, 0x103400034], [], [],
    [0x111002202000000, 0x303000444], [0x222001101000000, 0x400400333], [], [0x214002103000000,
    0x4300143]],
   [[], [], [], [], [], [], [0x44403030000000, 0x220201110], [0x14302003000000, 0x210302140],
    [], [0x11100022000000, 0x330304440], [], [0x44003033000000, 0x220201110], [0x20401034000000,
    0x120401230], [0x2201011000000, 0x440403330], [], [], [], [0x32104021000000, 0x430104300],
    [0x22201011000000, 0x440403030], [0x32104021000000, 0x430100320], [], [0x41203012000000,
    0x340003410], [], [0x22201011000000, 0x400403330], [0x41203012000000, 0x40203410]],
   [[], [], [], [], [], [], [0x103400230000000, 0x123001204], [0x404400303000000, 0x222001101],
    [0x101100022000000, 0x333004404], [], [], [0x204000143000000, 0x214002103],
    [0x400400333000000, 0x222001101], [], [0x2200111000000, 0x444003303], [],
    [0x301200412000000, 0x341003400], [], [0x301200412000000, 0x341003002], [0x202200111000000,
    0x444000303], [], [], [0x402100321000000, 0x430004301], [0x402100321000000, 0x402004301],
    [0x202200111000000, 0x44003303]]]

/-- The algebra $1863_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1863 : Representable (ComplexAlgebra ra1863) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xdd11d6d745041041, 0x1dd59d0d75d6459d])
    ra1863Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
