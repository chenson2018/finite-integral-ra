/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms3.S0N1.RA0001
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1_{3}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1 :
    IsoClass.HasLeastMask (s := 0) (n := 1)
      [13, 14]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1)⟩⟧ 0x4f3a511 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1_{3}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra1Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [0x20000000], [], [0x100000], []],
   [[], [], [], [], [0x20100000], [0x20020000], [], [0x110000], []],
   [[], [], [], [], [], [0x220000000], [], [0x100100000], [0x20100000]]]

/-- The algebra $1_{3}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1 : Representable (ComplexAlgebra ra1) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1]
    (FastRef.words [0x4f3a511])
    ra1Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N1
