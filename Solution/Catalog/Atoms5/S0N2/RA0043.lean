/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0043
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $43_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra43`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra43 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra43)⟩⟧ 0x10fd250fa18a45184f924af885041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $43_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra43Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x200000000000, 0x20002000], [], [], [], [0x10000000,
    0x10001000], [], [], [], [], [], [], [], [0x200010000000, 0x40000000], [], [], [],
    [0x200010000000, 0x3000], []],
   [[], [], [], [], [], [], [0x201110000000, 0x40403003], [0x202202000000, 0x20202002],
    [0x203012000000, 0x40203002], [0x200412000000, 0x40203002], [], [0x1111000000, 0x10101001],
    [], [], [], [], [0x201111000000, 0x40403000], [], [], [0x201414000000, 0x40400002], [],
    [0x201111000000, 0x40003003], [], [0x203113000000, 0x203003], []],
   [[], [], [], [], [], [], [], [0x222200000000000, 0x22002020], [], [], [], [0x111000010000000,
    0x11001010], [0x220200010000000, 0x44003030], [0x301200010000000, 0x41003010],
    [0x41200010000000, 0x41003010], [], [], [0x222200010000000, 0x44003000], [],
    [0x244200010000000, 0x44000010], [], [], [0x222200010000000, 0x40003030],
    [0x323200010000000, 0x1003030], []],
   [[], [], [], [], [], [], [], [0x20200200000000, 0x20002222], [0x20200010000000, 0x40003232],
    [], [], [0x10000110000000, 0x10001111], [], [0x200110000000, 0x40003113], [], [],
    [0x40200110000000, 0x40003110], [0x20200410000000, 0x40003202], [0x20200110000000,
    0x40003033], [0x40200410000000, 0x40000412], [], [], [], [0x20200110000000, 0x3333], []],
   [[], [], [], [], [], [], [], [0x200202000000000, 0x222202000], [], [0x200200010000000,
    0x244203000], [], [0x100001010000000, 0x111101000], [], [], [0x201010000000, 0x141403000],
    [], [], [], [], [0x200201010000000, 0x444400000], [], [0x300201010000000, 0x141003000],
    [0x200203010000000, 0x240203000], [0x300203010000000, 0x301203000], [0x200201010000000,
    0x44403000]]]

/-- The algebra $43_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra43 : Representable (ComplexAlgebra ra43) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0x4f924af885041041, 0x10fd250fa18a4518])
    ra43Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
