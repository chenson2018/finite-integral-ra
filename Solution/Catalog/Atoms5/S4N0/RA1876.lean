/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1876
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1876_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1876`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1876 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1876)⟩⟧ 0x1dd59d0d75d6459dff11d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1876_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1876Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x100000100], [], [], [], [], [], [0x1000001000000, 0x100000000], [], [], [], [], [],
    [0x1000001000000, 0x100]],
   [[], [], [], [], [], [], [0x111101110000000, 0x11101011], [0x111101101000000, 0x11101011],
    [0x121101011000000, 0x21101011], [0x211100111000000, 0x11102011], [], [0x111001111000000,
    0x11101011], [0x110101111000000, 0x11101011], [0x101101211000000, 0x21101011],
    [0x11102111000000, 0x11102011], [], [0x111101111000000, 0x11102020], [0x111101111000000,
    0x11102002], [], [0x211102111000000, 0x11100022], [], [0x111101111000000, 0x22001011],
    [0x111101111000000, 0x20201011], [0x121101211000000, 0x2201011], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x101100111], [0x111101101000000, 0x101100111],
    [0x121101011000000, 0x101100211], [0x211100111000000, 0x201100111], [], [0x111001111000000,
    0x101100111], [0x110101111000000, 0x101100111], [0x101101211000000, 0x101100211],
    [0x11102111000000, 0x201100111], [], [0x111101111000000, 0x101100220], [0x111101111000000,
    0x101100202], [0x121101211000000, 0x101100022], [], [], [0x111101111000000, 0x202000111],
    [0x111101111000000, 0x200200111], [], [0x211102111000000, 0x2200111]],
   [[], [], [], [], [], [], [0x11101010000000, 0x110101110], [0x11101001000000, 0x110101110],
    [], [0x11100011000000, 0x210102110], [], [0x11001011000000, 0x110101110], [0x10101011000000,
    0x110101110], [0x1101011000000, 0x120101210], [], [], [], [0x11101011000000, 0x110102200],
    [0x22201011000000, 0x440403030], [0x32104021000000, 0x430100320], [], [0x11101011000000,
    0x220001110], [], [0x22201011000000, 0x400403330], [0x41203012000000, 0x40203410]],
   [[], [], [], [], [], [], [0x101100110000000, 0x111001101], [0x101100101000000, 0x111001101],
    [0x101100011000000, 0x121001201], [], [], [0x101000111000000, 0x111001101],
    [0x100100111000000, 0x111001101], [], [0x1100111000000, 0x211002101], [],
    [0x101100111000000, 0x111002200], [], [0x301200412000000, 0x341003002], [0x202200111000000,
    0x444000303], [], [], [0x101100111000000, 0x220001101], [0x402100321000000, 0x402004301],
    [0x202200111000000, 0x44003303]]]

/-- The algebra $1876_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1876 : Representable (ComplexAlgebra ra1876) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xff11d6f7c5041041, 0x1dd59d0d75d6459d])
    ra1876Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
