/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0693
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $693_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra693`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra693 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra693)⟩⟧ 0x1aed9d0ee9d6459ddd11d6d745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $693_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra693Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x30004000], [], [], [], [], [], [0x1000000,
    0x40003000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [0x110102200000000, 0x303300444], [0x340103020000000,
    0x302100421], [0x340100420000000, 0x302100421], [], [0x220001110000000, 0x404400333], [],
    [0x400204310000000, 0x401200312], [0x30204310000000, 0x401200312], [], [0x220201110000000,
    0x404400330], [0x110102220000000, 0x303300404], [0x120401230000000, 0x103400034], [], [],
    [0x220201110000000, 0x404000333], [0x110102220000000, 0x300300444], [], [0x210302140000000,
    0x4300143]],
   [[], [], [], [], [], [], [0x111002200000000, 0x33304044], [], [0x431004002000000,
    0x31204012], [0x431000302000000, 0x31204012], [], [], [0x220001101000000, 0x44403033],
    [0x302003401000000, 0x42103021], [0x42003401000000, 0x42103021], [], [0x111002202000000,
    0x33304040], [0x222001101000000, 0x44403003], [], [0x214002103000000, 0x14300043], [],
    [0x111002202000000, 0x33004044], [0x222001101000000, 0x40403033], [0x123001204000000,
    0x3401034], []],
   [[], [], [], [], [], [], [0x14302040000000, 0x210302140], [0x14302003000000, 0x210302140],
    [], [0x11100022000000, 0x330304440], [], [0x23001034000000, 0x120401230], [0x40403033000000,
    0x110102220], [0x2201011000000, 0x440403330], [], [], [], [0x42103021000000, 0x340103400],
    [0x22201011000000, 0x440403030], [0x42103021000000, 0x340100420], [], [0x31204012000000,
    0x430004310], [], [0x22201011000000, 0x400403330], [0x31204012000000, 0x30204310]],
   [[], [], [], [], [], [], [0x103400230000000, 0x123001204], [0x103400204000000, 0x123001204],
    [0x101100022000000, 0x333004404], [], [], [0x404000333000000, 0x111002202],
    [0x200300143000000, 0x214002103], [], [0x2200111000000, 0x444003303], [],
    [0x401200312000000, 0x431004300], [], [0x401200312000000, 0x431004002], [0x202200111000000,
    0x444000303], [], [], [0x302100421000000, 0x340003401], [0x302100421000000, 0x302003401],
    [0x202200111000000, 0x44003303]]]

/-- The algebra $693_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra693 : Representable (ComplexAlgebra ra693) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xdd11d6d745041041, 0x1aed9d0ee9d6459d])
    ra693Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
