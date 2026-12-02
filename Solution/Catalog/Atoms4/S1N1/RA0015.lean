/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0015
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $15_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra15`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra15 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra15)⟩⟧ 0x8fa8f464a6f28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $15_{37}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra15Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [0x100100000000000], [], [], [], [], [], [0x300000000100000], [], [],
    [0x200000100000], []],
   [[], [], [], [], [], [0x110101011000000], [0x110201020100000], [0x310101003100000], [],
    [0x330100011100000], [], [0x330001013100000], [], [0x100202011100000], [0x10202021100000],
    []],
   [[], [], [], [], [], [0x100111001000000], [0x100211000100000], [], [], [0x300110001100000],
    [0x300201001100000], [0x300031003100000], [], [], [0x222001100000], []],
   [[], [], [], [], [], [0x1110100010000000], [], [0x1310100000100000], [], [], [],
    [0x3330000010100000], [], [0x1100200010100000], [0x2010200020100000], [0x310200010100000]]]

/-- The algebra $15_{37}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra15 : Representable (ComplexAlgebra ra15) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 3, 2]
    (FastRef.words [0x8fa8f464a6f28421])
    ra15Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S1N1
