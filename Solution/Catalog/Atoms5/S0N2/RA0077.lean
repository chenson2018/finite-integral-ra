/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0077
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $77_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra77`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra77 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra77)⟩⟧ 0x16ffbd0fbbde47bdcf93defe85041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $77_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra77Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x200000000000, 0x20002000], [], [], [], [0x10000000,
    0x10001000], [], [], [], [], [], [], [], [0x100010000000, 0x10000000], [], [], [],
    [0x100010000000, 0x1000], []],
   [[], [], [], [], [], [], [0x220201110000000, 0x333303333], [0x220202202000000, 0x222202222],
    [0x220201011000000, 0x333303333], [0x220200111000000, 0x444404444], [], [0x110001111000000,
    0x111101111], [], [0x100101111000000, 0x111101111], [0x10101111000000, 0x111101111], [],
    [0x110101111000000, 0x111101110], [0x220204412000000, 0x444204402], [0x110101111000000,
    0x111101011], [0x110101111000000, 0x111100111], [], [0x110101111000000, 0x111001111],
    [0x220203312000000, 0x330203332], [0x110101111000000, 0x101101111], [0x110101111000000,
    0x11101111]],
   [[], [], [], [], [], [], [], [0x222201100000000, 0x333303333], [0x222201010000000,
    0x333303333], [0x222200110000000, 0x444404444], [], [0x111001110000000, 0x111101111],
    [0x220201110000000, 0x333303333], [0x101101110000000, 0x111101111], [0x11101110000000,
    0x111101111], [], [0x111101110000000, 0x111101110], [0x441201110000000, 0x441404404],
    [0x111101110000000, 0x111101011], [0x111101110000000, 0x111100111], [], [0x111101110000000,
    0x111001111], [0x331201110000000, 0x330303313], [0x111101110000000, 0x101101111],
    [0x111101110000000, 0x11101111]],
   [[], [], [], [], [], [], [0x223201110000000, 0x33303333], [0x222202202000000, 0x22202222],
    [0x222201011000000, 0x33303333], [0x222200111000000, 0x44404444], [], [0x111001111000000,
    0x11101111], [0x220201113000000, 0x33303333], [0x101101111000000, 0x11101111],
    [0x11101111000000, 0x11101111], [], [0x111101111000000, 0x11101110], [0x341203412000000,
    0x41203402], [0x111101111000000, 0x11101011], [0x111101111000000, 0x11100111], [],
    [0x111101111000000, 0x11001111], [0x331203312000000, 0x30203312], [0x111101111000000,
    0x1101111], []],
   [[], [], [], [], [], [], [0x223201110000000, 0x333303033], [0x222202202000000, 0x222202022],
    [0x222201011000000, 0x333303033], [0x222200111000000, 0x444403033], [], [0x111001111000000,
    0x111101011], [0x220201113000000, 0x333303033], [0x101101111000000, 0x111101011],
    [0x11101111000000, 0x111101011], [], [0x111101111000000, 0x111101010], [0x441204412000000,
    0x441204002], [], [0x111101111000000, 0x111100011], [], [0x111101111000000, 0x111001011],
    [0x331203312000000, 0x330203012], [0x111101111000000, 0x101101011], [0x111101111000000,
    0x11101011]]]

/-- The algebra $77_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra77 : Representable (ComplexAlgebra ra77) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0xcf93defe85041041, 0x16ffbd0fbbde47bd])
    ra77Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
