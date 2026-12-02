/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0030
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $30_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra30`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra30 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra30)⟩⟧ 0xede8fea46ef28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $30_{37}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra30Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [0x100100000000000], [], [], [], [], [], [0x100000000100000], [], [],
    [0x100000100000], []],
   [[], [], [], [], [], [0x1010111011000000], [0x1010111010100000], [0x2010211001100000], [],
    [0x1010220011100000], [0x2030203023300000], [0x2030033023300000], [], [0x1000111011100000],
    [], [0x30222033300000]],
   [[], [], [], [], [], [0x1110110011000000], [0x1110110010100000], [0x2110210001100000], [],
    [], [0x1110200011100000], [0x2310030023100000], [], [0x1100110011100000],
    [0x1010110011100000], [0x330220033300000]],
   [[], [], [], [], [], [0x1110111001000000], [0x1110111000100000], [], [],
    [0x1110220001100000], [0x2330203003300000], [0x3330022001100000], [], [0x1100111001100000],
    [0x1010111001100000], [0x110211001100000]]]

/-- The algebra $30_{37}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra30 : Representable (ComplexAlgebra ra30) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 3, 2]
    (FastRef.words [0xede8fea46ef28421])
    ra30Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S1N1
