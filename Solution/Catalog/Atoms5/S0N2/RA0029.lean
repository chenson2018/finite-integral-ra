/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0029
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $29_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra29`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra29 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra29)⟩⟧ 0x10cd250fa08241184f904af885041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $29_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra29Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x200000000000, 0x20002000], [], [], [], [0x10000000,
    0x10001000], [], [], [], [], [], [], [], [0x200010000000, 0x40000000], [], [], [],
    [0x200010000000, 0x3000], []],
   [[], [], [], [], [], [], [0x201110000000, 0x203002], [0x202202000000, 0x202002],
    [0x203012000000, 0x203002], [0x200412000000, 0x203002], [], [0x1111000000, 0x101001], [],
    [], [], [], [0x201111000000, 0x403000], [], [], [0x404444000000, 0x400004], [],
    [0x201111000000, 0x3003], [], [], []],
   [[], [], [], [], [], [], [], [0x222200000000000, 0x2002020], [], [], [], [0x111000010000000,
    0x1001010], [0x220200010000000, 0x1003010], [0x301200010000000, 0x1003010],
    [0x41200010000000, 0x1003010], [], [], [0x222200010000000, 0x4003000], [],
    [0x444400040000000, 0x4000040], [], [], [0x222200010000000, 0x3030], [], []],
   [[], [], [], [], [], [], [], [0x20200200000000, 0x20002200], [0x20200010000000, 0x20003200],
    [], [], [0x10000110000000, 0x10001100], [], [0x200110000000, 0x10003100], [], [], [], [],
    [0x20200110000000, 0x40003000], [0x40200410000000, 0x40000400], [], [], [],
    [0x20200110000000, 0x3300], []],
   [[], [], [], [], [], [], [], [0x200000000000, 0x222202000], [], [], [], [0x10000000,
    0x111101000], [], [], [], [], [], [], [], [0x200010000000, 0x444400000], [],
    [0x200010000000, 0x111003000], [0x200010000000, 0x220203000], [0x200010000000, 0x301203000],
    [0x200010000000, 0x41203000]]]

/-- The algebra $29_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra29 : Representable (ComplexAlgebra ra29) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0x4f904af885041041, 0x10cd250fa0824118])
    ra29Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
