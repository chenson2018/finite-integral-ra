/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S1N1.RA0023
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $23_{37}$ is representable
-/

@[expose] public section

namespace RACatalog.S1N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra23`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra23 :
    IsoClass.HasLeastMask (s := 1) (n := 1)
      [21, 42, 43, 26, 38, 37, 41]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra23)⟩⟧ 0xad68d6a46ad28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $23_{37}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra23Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [0x200100000000000], [], [], [], [], [], [0x300000000100000], [], [],
    [0x200000100000], []],
   [[], [], [], [], [], [], [0x2010031020000000], [0x2020011003000000], [],
    [0x3030020011000000], [0x1030003012000000], [], [], [0x3000022011000000], [],
    [0x20012031000000]],
   [[], [], [], [], [], [0x220110030000000], [], [0x120310000200000], [], [],
    [0x330200010100000], [0x310030020100000], [], [0x200120010300000], [0x30220010100000], []],
   [[], [], [], [], [], [0x1200103002000000], [0x2200101000300000], [], [],
    [0x3100300001200000], [], [0x3300002001100000], [], [], [0x2000201003100000],
    [0x300202001100000]]]

/-- The algebra $23_{37}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra23 : Representable (ComplexAlgebra ra23) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 3, 2]
    (FastRef.words [0xad68d6a46ad28421])
    ra23Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S1N1
