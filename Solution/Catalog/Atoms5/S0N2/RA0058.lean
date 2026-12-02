/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0058
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $58_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra58`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra58 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra58)⟩⟧ 0x14fd3d0fabca453d4f93cafa85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $58_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra58Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x200000000000, 0x20001000], [], [], [], [0x10000000,
    0x10001000], [], [], [], [], [], [], [], [0x200010000000, 0x20000000], [], [], [],
    [0x100010000000, 0x1000], []],
   [[], [], [], [], [], [], [0x20201110000000, 0x20201111], [0x20201202000000, 0x20201212],
    [0x20201011000000, 0x20201111], [0x20200212000000, 0x20201212], [], [0x10001111000000,
    0x10101111], [], [0x101111000000, 0x10101111], [], [], [0x20201111000000, 0x20201110],
    [0x20201212000000, 0x20201202], [0x20201111000000, 0x20201011], [0x20201212000000,
    0x20200212], [], [0x10101111000000, 0x10001111], [], [0x10101111000000, 0x101111], []],
   [[], [], [], [], [], [], [], [0x222201000000000, 0x222201010], [], [0x222200010000000,
    0x222201010], [], [0x111001010000000, 0x111101010], [0x120201010000000, 0x121201010],
    [0x101101010000000, 0x111101010], [0x21201010000000, 0x121201010], [], [],
    [0x222201010000000, 0x222201000], [], [0x222201010000000, 0x222200010], [],
    [0x111101010000000, 0x111001010], [0x121201010000000, 0x120201010], [0x111101010000000,
    0x101101010], [0x121201010000000, 0x21201010]],
   [[], [], [], [], [], [], [0x20201110000000, 0x20201111], [0x20201202000000, 0x20201212],
    [0x20201011000000, 0x20201111], [0x20200212000000, 0x20201212], [], [0x10001111000000,
    0x10101111], [], [0x101111000000, 0x10101111], [], [], [0x20201111000000, 0x20201110],
    [0x20201212000000, 0x20201202], [0x20201111000000, 0x20201011], [0x20201212000000,
    0x20200212], [], [0x10101111000000, 0x10001111], [], [0x10101111000000, 0x101111], []],
   [[], [], [], [], [], [], [], [0x222201000000000, 0x222201010], [], [0x222200010000000,
    0x222201010], [], [0x111001010000000, 0x111101010], [0x120201010000000, 0x121201010],
    [0x101101010000000, 0x111101010], [0x21201010000000, 0x121201010], [], [],
    [0x222201010000000, 0x222201000], [], [0x222201010000000, 0x222200010], [],
    [0x111101010000000, 0x111001010], [0x121201010000000, 0x120201010], [0x111101010000000,
    0x101101010], [0x121201010000000, 0x21201010]]]

/-- The algebra $58_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra58 : Representable (ComplexAlgebra ra58) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0x4f93cafa85041041, 0x14fd3d0fabca453d])
    ra58Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
