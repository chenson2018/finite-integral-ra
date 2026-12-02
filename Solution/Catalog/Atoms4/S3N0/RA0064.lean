/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0064
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $64_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra64`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra64 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra64)⟩⟧ 0x7ee8efe4eef28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $64_{65}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra64Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [0x1000010000000000], [], [], [], [], [0x1000000000100000], [], [], [],
    [], [0x10000100000]],
   [[], [], [], [], [], [0x1110111011000000], [0x1110111010100000], [0x1110111001100000], [],
    [0x1110110011100000], [0x1110101011100000], [0x1110011011100000], [], [0x1100111011100000],
    [0x1010111011100000], [0x110111011100000]],
   [[], [], [], [], [], [0x1110111011000000], [0x1110111010100000], [0x1110111001100000], [],
    [0x1110110011100000], [0x1110101011100000], [0x1110011011100000], [], [0x1100111011100000],
    [0x1010111011100000], [0x110111011100000]],
   [[], [], [], [], [], [0x110111011000000], [0x110111010100000], [0x110111001100000], [],
    [0x110110011100000], [0x110101011100000], [0x110011011100000], [], [0x100111011100000],
    [0x10111011100000], []]]

/-- The algebra $64_{65}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra64 : Representable (ComplexAlgebra ra64) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3]
    (FastRef.words [0x7ee8efe4eef28421])
    ra64Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S3N0
