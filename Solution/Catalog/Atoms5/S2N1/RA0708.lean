/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0708
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $708_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra708`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra708 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra708)⟩⟧ 0x1aed9d0ee9d6459dff11d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $708_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra708Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10001000], [], [], [], [], [], [], [0x1000001000000, 0x10000000], [], [], [],
    [0x1000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x101100111], [0x111101101000000, 0x101100111],
    [0x121101011000000, 0x101100211], [0x211100111000000, 0x201100111], [], [0x111001111000000,
    0x101100111], [0x110101111000000, 0x101100111], [0x101101211000000, 0x101100211],
    [0x11102111000000, 0x201100111], [], [0x111101111000000, 0x101100220], [0x111101111000000,
    0x101100202], [0x121101211000000, 0x101100022], [], [], [0x111101111000000, 0x202000111],
    [0x111101111000000, 0x200200111], [], [0x211102111000000, 0x2200111]],
   [[], [], [], [], [], [], [0x111101110000000, 0x11101011], [0x111101101000000, 0x11101011],
    [0x121101011000000, 0x21101011], [0x211100111000000, 0x11102011], [], [0x111001111000000,
    0x11101011], [0x110101111000000, 0x11101011], [0x101101211000000, 0x21101011],
    [0x11102111000000, 0x11102011], [], [0x111101111000000, 0x11102020], [0x111101111000000,
    0x11102002], [], [0x211102111000000, 0x11100022], [], [0x111101111000000, 0x22001011],
    [0x111101111000000, 0x20201011], [0x121101211000000, 0x2201011], []],
   [[], [], [], [], [], [], [0x11101010000000, 0x110101110], [0x11101001000000, 0x110101110],
    [], [0x11100011000000, 0x210102110], [], [0x11001011000000, 0x110101110], [0x10101011000000,
    0x110101110], [0x1101011000000, 0x120101210], [], [], [], [0x11101011000000, 0x110102200],
    [0x22201011000000, 0x440403030], [0x42103021000000, 0x340100420], [], [0x11101011000000,
    0x220001110], [], [0x22201011000000, 0x400403330], [0x31204012000000, 0x30204310]],
   [[], [], [], [], [], [], [0x101100110000000, 0x111001101], [0x101100101000000, 0x111001101],
    [0x101100011000000, 0x121001201], [], [], [0x101000111000000, 0x111001101],
    [0x100100111000000, 0x111001101], [], [0x1100111000000, 0x211002101], [],
    [0x101100111000000, 0x111002200], [], [0x401200312000000, 0x431004002], [0x202200111000000,
    0x444000303], [], [], [0x101100111000000, 0x220001101], [0x302100421000000, 0x302003401],
    [0x202200111000000, 0x44003303]]]

/-- The algebra $708_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra708 : Representable (ComplexAlgebra ra708) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xff11d6f7c5041041, 0x1aed9d0ee9d6459d])
    ra708Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
