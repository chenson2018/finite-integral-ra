/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0033
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $33_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra33`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra33 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra33)⟩⟧ 0xafe8f6e4eef28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $33_{37}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra33Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [0x100100000000000], [], [], [], [], [], [0x100000000100000], [], [],
    [0x100000100000], []],
   [[], [], [], [], [], [0x1110111011000000], [0x1110111010100000], [0x1110111001100000], [],
    [0x1110110011100000], [0x1110101011100000], [0x1110011011100000], [], [0x1100111011100000],
    [0x1010111011100000], [0x110111011100000]],
   [[], [], [], [], [], [0x110111011000000], [0x110111010100000], [0x110111001100000], [],
    [0x110110011100000], [0x110101011100000], [0x110011011100000], [], [0x100111011100000],
    [0x10111011100000], []],
   [[], [], [], [], [], [0x1110101011000000], [0x1110101010100000], [0x1110101001100000], [],
    [0x1110100011100000], [], [0x1110001011100000], [], [0x1100101011100000],
    [0x1010101011100000], [0x110101011100000]]]

/-- The algebra $33_{37}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra33 : Representable (ComplexAlgebra ra33) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 3, 2]
    (FastRef.words [0xafe8f6e4eef28421])
    ra33Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S1N1
