/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0149
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $149_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra149`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra149 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra149)⟩⟧ 0x2193501889a4109f2135a26c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $149_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra149Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x10001000], [], [], [], [], [], [0x2000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x10000000], [], [], [],
    [0x2000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x2001100000000, 0x110101101], [], [0x2001001000000, 0x110101101],
    [0x2000101000000, 0x110101101], [], [], [0x2202000000, 0x220202202], [], [], [],
    [0x2001101000000, 0x110101100], [], [0x2001101000000, 0x110101001], [0x2001101000000,
    0x110100101], [], [0x2001101000000, 0x110001101], [], [0x2001101000000, 0x100101101],
    [0x2001101000000, 0x10101101]],
   [[], [], [], [], [], [], [], [0x222200000000000, 0x1000010], [], [], [], [0x112000020000000,
    0x2000020], [0x220200020000000, 0x2000020], [0x102100020000000, 0x2000020],
    [0x12100020000000, 0x2000020], [], [], [0x222200010000000, 0x1000000], [], [], [], [],
    [0x222200010000000, 0x10], [], []],
   [[], [], [], [], [], [], [0x2001100000000, 0x100001], [], [0x2001001000000, 0x100001],
    [0x2000101000000, 0x100001], [], [], [0x2202000000, 0x200002], [], [], [], [0x2001101000000,
    0x100000], [], [], [], [], [0x2001101000000, 0x1], [], [], []],
   [[], [], [], [], [], [], [0x2001100000000, 0x100001], [], [0x2001001000000, 0x100001],
    [0x2000101000000, 0x100001], [], [], [0x2202000000, 0x200002], [], [], [], [0x2001101000000,
    0x100000], [], [], [], [], [0x2001101000000, 0x1], [], [], []]]

/-- The algebra $149_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra149 : Representable (ComplexAlgebra ra149) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xf2135a26c5041041, 0x2193501889a4109])
    ra149Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
