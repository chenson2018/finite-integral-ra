/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0071
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $71_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra71`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra71 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra71)⟩⟧ 0x1cfdbd0febce45bdcf93cefe85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $71_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra71Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x200000000000, 0x20002000], [], [], [], [0x10000000,
    0x10001000], [], [], [], [], [], [], [], [0x100010000000, 0x30000000], [], [], [],
    [0x100010000000, 0x1000], []],
   [[], [], [], [], [], [], [0x220201110000000, 0x44403333], [0x220202202000000, 0x22202222],
    [0x330301011000000, 0x11101111], [0x340200412000000, 0x41203412], [], [0x110001111000000,
    0x11101111], [], [0x100101111000000, 0x11101111], [0x30101311000000, 0x31101311], [],
    [0x110101111000000, 0x33301110], [0x220202222000000, 0x22202202], [0x110101111000000,
    0x33301011], [0x220202222000000, 0x22200222], [], [0x110101111000000, 0x11001111],
    [0x220202222000000, 0x20204444], [0x110101111000000, 0x1101111], []],
   [[], [], [], [], [], [], [], [0x222201100000000, 0x444403033], [0x333301010000000,
    0x111101011], [0x222200220000000, 0x222202022], [], [0x111001110000000, 0x111101011],
    [0x220201110000000, 0x444403033], [0x101101110000000, 0x111101011], [0x31101310000000,
    0x131101011], [], [0x111101110000000, 0x333301010], [0x222201110000000, 0x444403003], [],
    [0x222202220000000, 0x222200022], [], [0x111101110000000, 0x111001011], [0x222201110000000,
    0x440403033], [0x111101110000000, 0x101101011], [0x131101310000000, 0x31101011]],
   [[], [], [], [], [], [], [0x33301110000000, 0x110101111], [0x22202202000000, 0x220202222],
    [0x22201011000000, 0x440403333], [0x22200222000000, 0x220202222], [], [0x11001111000000,
    0x110101111], [0x10301113000000, 0x110301113], [0x1101111000000, 0x110101111], [], [],
    [0x11101111000000, 0x330301110], [0x41203412000000, 0x340203402], [0x11101111000000,
    0x330301011], [0x41203412000000, 0x340200412], [], [0x11101111000000, 0x110001111], [],
    [0x11101111000000, 0x100101111], [0x31101311000000, 0x30101311]],
   [[], [], [], [], [], [], [0x333301010000000, 0x111101110], [0x222202002000000, 0x222202220],
    [], [0x222200011000000, 0x444403330], [], [0x111001011000000, 0x111101110],
    [0x110301013000000, 0x111301110], [0x101101011000000, 0x111101110], [0x31101011000000,
    0x131101310], [], [], [0x222202022000000, 0x222202200], [0x111101011000000, 0x333301010],
    [0x222201011000000, 0x444400330], [], [0x111101011000000, 0x111001110], [0x341203012000000,
    0x340203410], [0x111101011000000, 0x101101110], [0x131101011000000, 0x31101310]]]

/-- The algebra $71_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra71 : Representable (ComplexAlgebra ra71) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0xcf93cefe85041041, 0x1cfdbd0febce45bd])
    ra71Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
