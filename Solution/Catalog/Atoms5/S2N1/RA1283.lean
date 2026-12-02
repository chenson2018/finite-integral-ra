/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1283
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1283_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1283`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1283 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1283)⟩⟧ 0x1edfbd0ffade43bdff13def745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1283_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1283Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x20002000], [], [], [], [], [], [0x1000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x20000000], [], [], [],
    [0x2000001000000, 0x2000], []],
   [[], [], [], [], [], [], [], [0x222102200000000, 0x222102221], [0x222102020000000,
    0x222102221], [0x322100220000000, 0x322103221], [], [0x222001110000000, 0x222202222],
    [0x220201110000000, 0x222202222], [0x202201110000000, 0x222202222], [0x22201110000000,
    0x322203222], [], [0x222201110000000, 0x222203330], [0x222201110000000, 0x222203303],
    [0x344401110000000, 0x344403044], [0x344401110000000, 0x344400444], [], [0x222201110000000,
    0x222002222], [0x222201110000000, 0x220202222], [0x222201110000000, 0x202202222],
    [0x444401110000000, 0x44403333]],
   [[], [], [], [], [], [], [0x222202220000000, 0x202202222], [0x222102202000000, 0x202102221],
    [0x222102022000000, 0x202102221], [0x322100222000000, 0x302103221], [], [0x222001112000000,
    0x202202222], [0x220201111000000, 0x202202222], [0x202201111000000, 0x202202222],
    [0x22201111000000, 0x302203222], [], [0x222201112000000, 0x202203330], [0x222201111000000,
    0x202203303], [0x344401111000000, 0x304403044], [0x344401111000000, 0x304400444], [],
    [0x222201112000000, 0x202002222], [0x222201111000000, 0x200202222], [], [0x444401111000000,
    0x4403333]],
   [[], [], [], [], [], [], [0x222202220000000, 0x222202202], [0x222102202000000, 0x222102201],
    [0x222102022000000, 0x222102201], [0x322100222000000, 0x322103201], [], [0x222001112000000,
    0x222202202], [0x220201111000000, 0x222202202], [0x202201111000000, 0x222202202],
    [0x22201111000000, 0x322203202], [], [0x222201112000000, 0x222203300], [],
    [0x222201111000000, 0x222203003], [0x344401111000000, 0x344400404], [], [0x222201112000000,
    0x222002202], [0x222201111000000, 0x220202202], [0x222201111000000, 0x202202202],
    [0x444401111000000, 0x44403303]],
   [[], [], [], [], [], [], [0x22202220000000, 0x222202222], [0x22102202000000, 0x222102221],
    [0x22102022000000, 0x222102221], [0x22100222000000, 0x322103221], [], [0x22001112000000,
    0x222202222], [0x20201111000000, 0x222202222], [0x2201111000000, 0x222202222], [], [],
    [0x22201112000000, 0x222203330], [0x22201111000000, 0x222203303], [0x44401111000000,
    0x444403043], [0x22201111000000, 0x444400333], [], [0x22201112000000, 0x222002222],
    [0x22201111000000, 0x220202222], [0x22201111000000, 0x202202222], [0x22201111000000,
    0x22203222]]]

/-- The algebra $1283_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1283 : Representable (ComplexAlgebra ra1283) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xff13def745041041, 0x1edfbd0ffade43bd])
    ra1283Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
