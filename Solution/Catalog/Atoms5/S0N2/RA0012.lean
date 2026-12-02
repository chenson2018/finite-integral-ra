/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0012
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $12_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra12`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra12 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra12)⟩⟧ 0x10c90d0ca0c2410d4f90c2fa85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $12_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra12Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x200000000000, 0x20001000], [], [], [], [0x10000000,
    0x10001000], [], [], [], [], [], [], [], [0x200010000000, 0x40000000], [], [], [],
    [0x100010000000, 0x3000], []],
   [[], [], [], [], [], [], [0x20201110000000, 0x200011], [0x20201202000000, 0x200012],
    [0x40203011000000, 0x200011], [0x40200412000000, 0x200012], [], [0x10001111000000,
    0x100011], [], [0x103311000000, 0x100011], [], [], [0x20201111000000, 0x400030],
    [0x20201212000000, 0x400004], [], [], [], [0x10101111000000, 0x33], [], [], []],
   [[], [], [], [], [], [], [], [0x222201000000000, 0x2200010], [], [0x442200010000000,
    0x2200010], [], [0x111001010000000, 0x1100010], [0x120201010000000, 0x1200010],
    [0x301103010000000, 0x1100010], [0x41203010000000, 0x1200010], [], [], [0x222201010000000,
    0x4400000], [], [], [], [0x111101010000000, 0x3000030], [0x121201010000000, 0x400030], [],
    []],
   [[], [], [], [], [], [], [0x200010000000, 0x20001100], [0x200002000000, 0x20001200], [], [],
    [], [0x11000000, 0x10001100], [], [], [], [], [], [], [0x200011000000, 0x40003000],
    [0x200012000000, 0x40000400], [], [], [], [0x100011000000, 0x3300], []],
   [[], [], [], [], [], [], [], [0x2200000000000, 0x220001000], [], [], [], [0x1000010000000,
    0x110001000], [0x200010000000, 0x120001000], [], [], [], [], [], [], [0x2200010000000,
    0x440000000], [], [], [], [0x1100010000000, 0x300003000], [0x1200010000000, 0x40003000]]]

/-- The algebra $12_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra12 : Representable (ComplexAlgebra ra12) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0x4f90c2fa85041041, 0x10c90d0ca0c2410d])
    ra12Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
