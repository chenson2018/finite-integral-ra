/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0082
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $82_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra82`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra82 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra82)⟩⟧ 0x1fc5250c7d8a4519f3124a37c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $82_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra82Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x400000300], [], [], [], [], [], [0x2000001000000, 0x400000000], [], [], [], [], [],
    [0x2000001000000, 0x300]],
   [[], [], [], [], [], [], [0x1101110000000, 0x100100101], [0x2104301000000, 0x400100301],
    [0x2104021000000, 0x400100301], [0x2100321000000, 0x400100301], [], [0x2001111000000,
    0x400400303], [0x202222000000, 0x200200202], [], [], [], [0x2201111000000, 0x400400300], [],
    [0x3303333000000, 0x300300003], [], [], [0x2201111000000, 0x400000303], [], [],
    [0x4404444000000, 0x400404]],
   [[], [], [], [], [], [], [0x111100010000000, 0x101000110], [0x222200001000000, 0x404000330],
    [], [], [], [0x432000021000000, 0x402000320], [0x220200011000000, 0x404000330],
    [0x402100021000000, 0x402000320], [0x32100021000000, 0x402000320], [], [],
    [0x222200011000000, 0x404000300], [0x333300033000000, 0x303000030], [], [], [],
    [0x222200011000000, 0x400000330], [], [0x444400044000000, 0x4000440]],
   [[], [], [], [], [], [], [0x11000100000000, 0x110001111], [], [0x22000001000000,
    0x440003333], [], [], [], [0x20000202000000, 0x220002222], [0x2000101000000, 0x440003333],
    [], [], [0x32000301000000, 0x430004320], [0x32000301000000, 0x430004301], [0x22000101000000,
    0x440003033], [0x32000301000000, 0x430000321], [], [], [], [0x22000101000000, 0x400003333],
    [0x44000404000000, 0x40004444]],
   [[], [], [], [], [], [], [0x101001000000000, 0x111101100], [], [], [0x202000001000000,
    0x444403300], [], [], [0x200002002000000, 0x222202200], [], [0x2001001000000, 0x444403300],
    [], [], [], [0x303003003000000, 0x333303000], [0x202001001000000, 0x444400300], [],
    [0x402004001000000, 0x432004300], [0x402004001000000, 0x430104300], [0x402004001000000,
    0x402104300], [0x202001001000000, 0x44403300]]]

/-- The algebra $82_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra82 : Representable (ComplexAlgebra ra82) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xf3124a37c5041041, 0x1fc5250c7d8a4519])
    ra82Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
