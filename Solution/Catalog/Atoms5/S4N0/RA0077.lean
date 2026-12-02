/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0077
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $77_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra77`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra77 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra77)⟩⟧ 0x1f85250824824509f3124237c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $77_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra77Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x400000200], [], [], [], [], [], [0x2000001000000, 0x400000000], [], [], [], [], [],
    [0x2000001000000, 0x400]],
   [[], [], [], [], [], [], [0x1101110000000, 0x100100001], [0x2104201000000, 0x400100001],
    [0x2104021000000, 0x400100001], [0x2100421000000, 0x400100001], [], [0x2001111000000,
    0x400400002], [0x202222000000, 0x200200002], [], [], [], [0x2201111000000, 0x400400000], [],
    [], [], [], [0x2201111000000, 0x400000004], [], [], [0x4404444000000, 0x400004]],
   [[], [], [], [], [], [], [0x111100010000000, 0x101000010], [0x222200001000000, 0x404000010],
    [], [], [], [0x412000021000000, 0x402000020], [0x220200011000000, 0x404000020],
    [0x402100021000000, 0x402000020], [0x42100021000000, 0x402000020], [], [],
    [0x222200011000000, 0x404000000], [], [], [], [], [0x222200011000000, 0x400000040], [],
    [0x444400044000000, 0x4000040]],
   [[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x400000200], [], [], [], [], [], [0x2000001000000, 0x400000000], [], [], [], [], [],
    [0x2000001000000, 0x400]],
   [[], [], [], [], [], [], [0x101001000000000, 0x111101000], [], [], [0x202000001000000,
    0x444401000], [], [], [0x200002002000000, 0x222202000], [], [0x2001001000000, 0x444402000],
    [], [], [], [], [0x202001001000000, 0x444400000], [], [0x402004001000000, 0x412004000],
    [0x402004001000000, 0x420104000], [0x402004001000000, 0x402104000], [0x202001001000000,
    0x44404000]]]

/-- The algebra $77_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra77 : Representable (ComplexAlgebra ra77) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xf3124237c5041041, 0x1f85250824824509])
    ra77Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
