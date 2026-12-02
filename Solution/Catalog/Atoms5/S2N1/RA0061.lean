/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0061
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $61_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra61`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra61 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra61)⟩⟧ 0x8090500c0824109f3104237c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $61_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra61Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x20002000], [], [], [], [], [], [], [0x2000001000000, 0x30000000], [], [], [],
    [0x2000001000000, 0x4000], []],
   [[], [], [], [], [], [], [0x1101110000000, 0x100001], [0x1102201000000, 0x100001],
    [0x2104021000000, 0x100001], [0x2100321000000, 0x100001], [], [0x1001111000000, 0x200002],
    [0x102211000000, 0x200002], [], [], [], [0x2201111000000, 0x300000], [], [], [], [],
    [0x2201111000000, 0x4], [], [], []],
   [[], [], [], [], [], [], [0x111100010000000, 0x1000010], [0x221100001000000, 0x1000010], [],
    [], [], [0x111000011000000, 0x2000020], [0x220100011000000, 0x2000020], [0x402100021000000,
    0x2000020], [0x32100021000000, 0x2000020], [], [], [0x222200011000000, 0x3000000], [], [],
    [], [], [0x222200011000000, 0x40], [], []],
   [[], [], [], [], [], [], [0x1000000000000, 0x100000000], [], [], [], [], [], [0x1000000,
    0x200000000], [], [], [], [], [], [], [], [], [], [], [], [0x2000001000000]],
   [[], [], [], [], [], [], [0x1000000000000, 0x100], [], [], [], [], [], [0x1000000, 0x200],
    [], [], [], [], [], [0x2000001000000], [], [], [], [], [], []]]

/-- The algebra $61_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra61 : Representable (ComplexAlgebra ra61) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xf3104237c5041041, 0x8090500c0824109])
    ra61Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
