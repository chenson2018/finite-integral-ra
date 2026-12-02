/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1238
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1238_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1238`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1238 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1238)⟩⟧ 0x1edf9d0efade43bdff13d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1238_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1238Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10001000], [], [], [], [], [], [], [0x1000001000000, 0x10000000], [], [], [],
    [0x1000001000000, 0x1000], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x111100111], [0x111101101000000, 0x111100111],
    [0x121101011000000, 0x121100211], [0x111100111000000, 0x111100111], [], [0x111001111000000,
    0x111100111], [0x110101111000000, 0x111100111], [0x101101211000000, 0x121100211],
    [0x11101111000000, 0x111100111], [], [0x111101111000000, 0x111100110], [0x111101111000000,
    0x111100101], [0x121101211000000, 0x121100011], [], [], [0x111101111000000, 0x222000111],
    [0x111101111000000, 0x220200111], [0x121101211000000, 0x202200211], [0x111101111000000,
    0x22200111]],
   [[], [], [], [], [], [], [0x111101110000000, 0x101101111], [0x111101101000000, 0x101101111],
    [0x121101011000000, 0x101101211], [0x111100111000000, 0x101101111], [], [0x111001111000000,
    0x101101111], [0x110101111000000, 0x101101111], [0x101101211000000, 0x101101211],
    [0x11101111000000, 0x101101111], [], [0x111101111000000, 0x101101110], [0x111101111000000,
    0x101101101], [0x121101211000000, 0x101101011], [0x111101111000000, 0x101100111], [],
    [0x111101111000000, 0x202001111], [0x111101111000000, 0x200201111], [], [0x111101111000000,
    0x2201111]],
   [[], [], [], [], [], [], [0x111101010000000, 0x111101101], [0x111101001000000, 0x111101101],
    [], [0x111100011000000, 0x111101101], [], [0x111001011000000, 0x111101101],
    [0x110101011000000, 0x111101101], [0x101101011000000, 0x121101201], [0x11101011000000,
    0x111101101], [], [0x111101011000000, 0x111101100], [], [0x121101011000000, 0x121101001],
    [0x111101011000000, 0x111100101], [], [0x111101011000000, 0x222001101], [0x111101011000000,
    0x220201101], [0x121101011000000, 0x202201201], [0x111101011000000, 0x22201101]],
   [[], [], [], [], [], [], [0x11101110000000, 0x111001111], [0x11101101000000, 0x111001111],
    [0x21101011000000, 0x121001211], [0x11100111000000, 0x111001111], [], [0x11001111000000,
    0x111001111], [0x10101111000000, 0x111001111], [0x1101211000000, 0x121001211], [], [],
    [0x11101111000000, 0x111001110], [0x11101111000000, 0x111001101], [0x21101211000000,
    0x121001011], [0x11101111000000, 0x111000111], [], [], [0x11101111000000, 0x220001111],
    [0x21101211000000, 0x202001211], [0x11101111000000, 0x22001111]]]

/-- The algebra $1238_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1238 : Representable (ComplexAlgebra ra1238) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xff13d6f7c5041041, 0x1edf9d0efade43bd])
    ra1238Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
