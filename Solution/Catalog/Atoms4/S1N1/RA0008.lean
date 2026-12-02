/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0008
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $8_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra8`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra8 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra8)⟩⟧ 0x8d28d42422f28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $8_{37}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra8Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [0x100100000000000], [], [], [], [], [], [0x300000000100000], [], [],
    [0x200000100000], []],
   [[], [], [], [], [], [0x10001011000000], [0x10001020100000], [0x10001003100000], [],
    [0x30000011100000], [], [], [], [0x2011100000], [], []],
   [[], [], [], [], [], [0x100110000000000], [], [], [], [], [0x300200000100000],
    [0x300030000100000], [], [], [0x220000100000], []],
   [[], [], [], [], [], [0x1100100000000000], [], [], [], [], [], [0x3300000000100000], [], [],
    [0x2000200000100000], [0x300200000100000]]]

/-- The algebra $8_{37}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra8 : Representable (ComplexAlgebra ra8) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 3, 2]
    (FastRef.words [0x8d28d42422f28421])
    ra8Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S1N1
