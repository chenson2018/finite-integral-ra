/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0010
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $10_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra10`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra10 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra10)⟩⟧ 0x18c9050ce08241086f9042f985041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $10_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra10Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x100000000000, 0x20002000], [], [], [], [0x10000000,
    0x10001000], [], [], [], [], [], [], [], [0x200010000000, 0x30000000], [], [], [],
    [0x200010000000, 0x3000], []],
   [[], [], [], [], [], [], [0x1101110000000, 0x200002], [0x1102201000000, 0x200002],
    [0x1203012000000, 0x200002], [0x1200312000000, 0x200002], [], [0x1001111000000, 0x100001],
    [0x102211000000, 0x100001], [], [], [], [0x2201111000000, 0x300000], [], [], [], [],
    [0x2201111000000, 0x3], [], [], []],
   [[], [], [], [], [], [], [0x111100010000000, 0x2000020], [0x221100001000000, 0x2000020], [],
    [], [], [0x111000011000000, 0x1000010], [0x220100011000000, 0x1000010], [0x301200012000000,
    0x1000010], [0x31200012000000, 0x1000010], [], [], [0x222200011000000, 0x3000000], [], [],
    [], [], [0x222200011000000, 0x30], [], []],
   [[], [], [], [], [], [], [], [0x100000000000, 0x220002200], [], [], [], [0x10000000,
    0x110001100], [], [], [], [], [], [], [0x200010000000, 0x330003000], [0x200010000000,
    0x330000300], [], [], [], [0x200010000000, 0x300003300], [0x200010000000, 0x30003300]],
   [[], [], [], [], [], [], [], [0x100000000000, 0x220002200], [], [], [], [0x10000000,
    0x110001100], [], [], [], [], [], [], [0x200010000000, 0x330003000], [0x200010000000,
    0x330000300], [], [], [], [0x200010000000, 0x300003300], [0x200010000000, 0x30003300]]]

/-- The algebra $10_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra10 : Representable (ComplexAlgebra ra10) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0x6f9042f985041041, 0x18c9050ce0824108])
    ra10Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
