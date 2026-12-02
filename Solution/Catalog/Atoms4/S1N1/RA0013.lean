/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0013
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $13_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra13`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra13 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra13)⟩⟧ 0x8da8f42426f28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $13_{37}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra13Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [0x100100000000000], [], [], [], [], [], [0x300000000100000], [], [],
    [0x200000100000], []],
   [[], [], [], [], [], [0x10101011000000], [0x10201020100000], [0x10201003100000], [],
    [0x30200011100000], [], [0x30003033300000], [], [0x202011100000], [], []],
   [[], [], [], [], [], [0x100110001000000], [0x100210000100000], [], [], [],
    [0x300200001100000], [0x300030003100000], [], [], [0x220001100000], []],
   [[], [], [], [], [], [0x1110100000000000], [], [], [], [], [], [0x3330000000100000], [],
    [0x1100200000100000], [0x2010200000100000], [0x310200000100000]]]

/-- The algebra $13_{37}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra13 : Representable (ComplexAlgebra ra13) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 3, 2]
    (FastRef.words [0x8da8f42426f28421])
    ra13Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S1N1
