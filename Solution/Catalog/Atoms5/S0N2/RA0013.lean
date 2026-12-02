/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0013
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $13_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra13`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra13 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra13)⟩⟧ 0x10c90d0ca0c2410d6f90c2fb85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $13_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra13Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x100000000000, 0x20001000], [], [], [], [0x10000000,
    0x10001000], [], [], [], [], [], [], [], [0x200010000000, 0x40000000], [], [], [],
    [0x100010000000, 0x3000], []],
   [[], [], [], [], [], [], [0x11101110000000, 0x200011], [0x21101201000000, 0x200011],
    [0x41203012000000, 0x200011], [0x41200412000000, 0x200012], [], [0x11001111000000,
    0x100011], [0x20101211000000, 0x100011], [0x1103311000000, 0x100011], [], [],
    [0x22201111000000, 0x400030], [0x22201222000000, 0x400004], [], [], [], [0x11101111000000,
    0x33], [], [], []],
   [[], [], [], [], [], [], [0x111101010000000, 0x2200010], [0x121101001000000, 0x2200010], [],
    [0x442200022000000, 0x2200010], [], [0x111001011000000, 0x1100010], [0x120101011000000,
    0x1100010], [0x301103011000000, 0x1100010], [0x41203012000000, 0x1200010], [], [],
    [0x222201011000000, 0x4400000], [], [], [], [0x111101011000000, 0x3000030],
    [0x122201011000000, 0x400030], [], []],
   [[], [], [], [], [], [], [0x100010000000, 0x20001100], [0x100001000000, 0x20001200], [], [],
    [], [0x11000000, 0x10001100], [], [], [], [], [], [], [0x200011000000, 0x40003000],
    [0x200012000000, 0x40000400], [], [], [], [0x100011000000, 0x3300], []],
   [[], [], [], [], [], [], [], [0x1100000000000, 0x220001000], [], [], [], [0x1000010000000,
    0x110001000], [0x100010000000, 0x120001000], [], [], [], [], [], [], [0x2200010000000,
    0x440000000], [], [], [], [0x1100010000000, 0x300003000], [0x1200010000000, 0x40003000]]]

/-- The algebra $13_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra13 : Representable (ComplexAlgebra ra13) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0x6f90c2fb85041041, 0x10c90d0ca0c2410d])
    ra13Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
