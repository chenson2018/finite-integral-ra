/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0226
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $226_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra226`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra226 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra226)⟩⟧ 0x1eff350ffb9a4739f3135a37c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $226_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra226Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x30003000], [], [], [], [], [], [], [0x2000001000000, 0x30000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x1101110000000, 0x110101101], [0x2103301000000, 0x330103301],
    [0x2103021000000, 0x330103301], [0x2100321000000, 0x330103301], [], [0x2001111000000,
    0x330303303], [0x202222000000, 0x220202202], [], [], [], [0x2201111000000, 0x330303300], [],
    [0x3303333000000, 0x330303003], [0x3303333000000, 0x330300303], [], [0x2201111000000,
    0x330003303], [], [0x3303333000000, 0x300303303], [0x3303333000000, 0x30303303]],
   [[], [], [], [], [], [], [0x111100010000000, 0x111001110], [0x222200001000000, 0x333003330],
    [], [], [], [0x332000021000000, 0x332003320], [0x220200011000000, 0x333003330],
    [0x302100021000000, 0x332003320], [0x32100021000000, 0x332003320], [], [],
    [0x222200011000000, 0x333003300], [0x333300033000000, 0x333003030], [0x333300033000000,
    0x333000330], [], [], [0x222200011000000, 0x330003330], [0x333300033000000, 0x303003330],
    [0x333300033000000, 0x33003330]],
   [[], [], [], [], [], [], [0x111001100000000, 0x111101111], [], [0x222001001000000,
    0x333303333], [0x222000101000000, 0x333303333], [], [], [0x220002202000000, 0x222202222],
    [0x202001101000000, 0x333303333], [0x22001101000000, 0x333303333], [], [0x332003301000000,
    0x332103320], [0x332003301000000, 0x332103301], [0x222001101000000, 0x333303033],
    [0x222001101000000, 0x333300333], [], [0x332003301000000, 0x332003321], [0x332003301000000,
    0x330103321], [0x222001101000000, 0x303303333], [0x222001101000000, 0x33303333]],
   [[], [], [], [], [], [], [0x111001100000000, 0x111101111], [], [0x222001001000000,
    0x333303333], [0x222000101000000, 0x333303333], [], [], [0x220002202000000, 0x222202222],
    [0x202001101000000, 0x333303333], [0x22001101000000, 0x333303333], [], [0x332003301000000,
    0x332103320], [0x332003301000000, 0x332103301], [0x222001101000000, 0x333303033],
    [0x222001101000000, 0x333300333], [], [0x332003301000000, 0x332003321], [0x332003301000000,
    0x330103321], [0x222001101000000, 0x303303333], [0x222001101000000, 0x33303333]]]

/-- The algebra $226_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra226 : Representable (ComplexAlgebra ra226) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xf3135a37c5041041, 0x1eff350ffb9a4739])
    ra226Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
