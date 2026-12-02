/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0075
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $75_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra75`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra75 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra75)⟩⟧ 0x10cd250fa0824119f3104a37c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $75_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra75Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x20003000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x1101110000000, 0x101001], [0x2103201000000, 0x103001],
    [0x2103021000000, 0x103001], [0x2100421000000, 0x103001], [], [0x2001111000000, 0x203003],
    [0x202222000000, 0x202002], [], [], [], [0x2201111000000, 0x403000], [], [],
    [0x4404444000000, 0x400004], [], [0x2201111000000, 0x3003], [], [], []],
   [[], [], [], [], [], [], [0x111100010000000, 0x1001010], [0x222200001000000, 0x1003030], [],
    [], [], [0x312000021000000, 0x2003020], [0x220200011000000, 0x2003030], [0x302100021000000,
    0x2003020], [0x42100021000000, 0x2003020], [], [], [0x222200011000000, 0x4003000], [],
    [0x444400044000000, 0x4000040], [], [], [0x222200011000000, 0x3030], [], []],
   [[], [], [], [], [], [], [0x11000100000000, 0x10001100], [], [0x12000001000000, 0x10003100],
    [], [], [], [0x20000201000000, 0x20003200], [0x2000101000000, 0x20003300], [], [], [], [],
    [0x22000101000000, 0x40003000], [0x42000401000000, 0x40000400], [], [], [],
    [0x22000101000000, 0x3300], []],
   [[], [], [], [], [], [], [0x1000000000000, 0x111101000], [], [], [], [], [], [0x1000000,
    0x222203000], [], [], [], [], [], [], [0x2000001000000, 0x444400000], [], [0x2000001000000,
    0x111003000], [0x2000001000000, 0x320103000], [0x2000001000000, 0x302103000],
    [0x2000001000000, 0x42103000]]]

/-- The algebra $75_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra75 : Representable (ComplexAlgebra ra75) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xf3104a37c5041041, 0x10cd250fa0824119])
    ra75Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
