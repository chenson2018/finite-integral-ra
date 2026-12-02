/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0310
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $310_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra310`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra310 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra310)⟩⟧ 0x19c08d0c64c6408c9c10c6c645041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $310_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra310Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x3000000000000, 0x100000100], [], [], [], [], [], [0x3000000,
    0x100000100], [], [], [], [], [], [0x1000001000000, 0x300000000], [], [], [], [], [],
    [0x1000001000000, 0x300]],
   [[], [], [], [], [], [], [], [], [0x330003000000000, 0x1100011], [0x330000300000000,
    0x1100011], [], [], [], [0x300003300000000, 0x1100011], [0x30003300000000, 0x1100011], [],
    [0x110001100000000, 0x3300030], [0x110001100000000, 0x3300003], [], [], [],
    [0x110001100000000, 0x3000033], [0x110001100000000, 0x300033], [], []],
   [[], [], [], [], [], [], [], [], [0x30003000000000, 0x100011], [0x30000300000000, 0x100011],
    [], [], [], [0x3300000000, 0x100011], [], [], [0x10001100000000, 0x300030],
    [0x10001100000000, 0x300003], [], [], [], [0x10001100000000, 0x33], [], [], []],
   [[], [], [], [], [], [], [0x3300030000000, 0x110001100], [0x3300003000000, 0x110001100], [],
    [], [], [0x3000033000000, 0x110001100], [0x300033000000, 0x110001100], [], [], [], [], [],
    [0x1100011000000, 0x330003000], [0x1100011000000, 0x330000300], [], [], [],
    [0x1100011000000, 0x300003300], [0x1100011000000, 0x30003300]],
   [[], [], [], [], [], [], [0x300030000000, 0x110001100], [0x300003000000, 0x110001100], [],
    [], [], [0x33000000, 0x110001100], [], [], [], [], [], [], [0x100011000000, 0x330003000],
    [0x100011000000, 0x330000300], [], [], [], [0x100011000000, 0x300003300], [0x100011000000,
    0x30003300]]]

/-- The algebra $310_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra310 : Representable (ComplexAlgebra ra310) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x9c10c6c645041041, 0x19c08d0c64c6408c])
    ra310Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
