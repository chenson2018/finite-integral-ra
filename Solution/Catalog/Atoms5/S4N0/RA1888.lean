/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1888
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1888_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1888`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1888 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1888)⟩⟧ 0x1dd59d0d7dde459dff11def7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1888_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1888Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x100000100], [], [], [], [], [], [0x1000001000000, 0x100000000], [], [], [], [], [],
    [0x1000001000000, 0x100]],
   [[], [], [], [], [], [], [0x111101110000000, 0x11101111], [0x111101101000000, 0x11101111],
    [0x111101011000000, 0x11101111], [0x211100111000000, 0x11102111], [], [0x111001111000000,
    0x11101111], [0x110101111000000, 0x11101111], [0x101101111000000, 0x11101111],
    [0x11102111000000, 0x11102111], [], [0x111101111000000, 0x11101110], [0x111101111000000,
    0x11101101], [0x111101111000000, 0x11101011], [0x211102111000000, 0x11100111], [],
    [0x111101111000000, 0x22001111], [0x111101111000000, 0x20201111], [0x111101111000000,
    0x2201111], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x101100111], [0x111101101000000, 0x101100111],
    [0x111101011000000, 0x101100111], [0x211100111000000, 0x201100111], [], [0x111001111000000,
    0x101100111], [0x110101111000000, 0x101100111], [0x101101111000000, 0x101100111],
    [0x11102111000000, 0x201100111], [], [0x111101111000000, 0x101100110], [0x111101111000000,
    0x101100101], [0x111101111000000, 0x101100011], [], [], [0x111101111000000, 0x202000111],
    [0x111101111000000, 0x200200111], [], [0x211102111000000, 0x2200111]],
   [[], [], [], [], [], [], [0x11101110000000, 0x110101111], [0x11101101000000, 0x110101111],
    [0x11101011000000, 0x110101111], [0x11100111000000, 0x210102111], [], [0x11001111000000,
    0x110101111], [0x10101111000000, 0x110101111], [0x1101111000000, 0x110101111], [], [],
    [0x11101111000000, 0x110101110], [0x11101111000000, 0x110101101], [0x11101111000000,
    0x110101011], [0x11102111000000, 0x310100111], [], [0x11101111000000, 0x220001111], [],
    [0x11101111000000, 0x300201111], [0x11103111000000, 0x30303111]],
   [[], [], [], [], [], [], [0x101100110000000, 0x111001101], [0x101100101000000, 0x111001101],
    [0x101100011000000, 0x111001101], [], [], [0x101000111000000, 0x111001101],
    [0x100100111000000, 0x111001101], [], [0x1100111000000, 0x211002101], [],
    [0x101100111000000, 0x111001100], [], [0x101100111000000, 0x111001001], [0x301100111000000,
    0x311000101], [], [], [0x101100111000000, 0x220001101], [0x101100111000000, 0x303001101],
    [0x202200111000000, 0x44003303]]]

/-- The algebra $1888_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1888 : Representable (ComplexAlgebra ra1888) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0xff11def7c5041041, 0x1dd59d0d7dde459d])
    ra1888Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
