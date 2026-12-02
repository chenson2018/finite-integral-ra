/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0011
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $11_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra11`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra11 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra11)⟩⟧ 0x10c90d0ca0c2410d0c90c2ca05041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $11_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra11Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x400000000000, 0x20001000], [], [], [], [0x30000000,
    0x10001000], [], [], [], [], [], [], [], [0x200010000000, 0x40000000], [], [], [],
    [0x100010000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x40003000000000, 0x200011], [0x40000400000000, 0x200012],
    [], [], [], [0x3300000000, 0x100011], [], [], [0x20001100000000, 0x400030],
    [0x20001200000000, 0x400004], [], [], [], [0x10001100000000, 0x33], [], [], []],
   [[], [], [], [], [], [], [], [], [], [0x440000000000000, 0x2200010], [], [], [],
    [0x300003000000000, 0x1100010], [0x40003000000000, 0x1200010], [], [], [0x220001000000000,
    0x4400000], [], [], [], [0x110001000000000, 0x3000030], [0x120001000000000, 0x400030], [],
    []],
   [[], [], [], [], [], [], [0x400030000000, 0x20001100], [0x400004000000, 0x20001200], [], [],
    [], [0x33000000, 0x10001100], [], [], [], [], [], [], [0x200011000000, 0x40003000],
    [0x200012000000, 0x40000400], [], [], [], [0x100011000000, 0x3300], []],
   [[], [], [], [], [], [], [], [0x4400000000000, 0x220001000], [], [], [], [0x3000030000000,
    0x110001000], [0x400030000000, 0x120001000], [], [], [], [], [], [], [0x2200010000000,
    0x440000000], [], [], [], [0x1100010000000, 0x300003000], [0x1200010000000, 0x40003000]]]

/-- The algebra $11_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra11 : Representable (ComplexAlgebra ra11) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0xc90c2ca05041041, 0x10c90d0ca0c2410d])
    ra11Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
