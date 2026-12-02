/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0579
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $579_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra579`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra579 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra579)⟩⟧ 0xd949d093d5e44947f11def7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $579_{3013}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra579Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x100000100], [], [], [], [], [], [0x1000000,
    0x100000100], [], [], [], [], [], [0x1000001000000, 0x100000000], [], [], [], [], [],
    [0x1000001000000, 0x100]],
   [[], [], [], [], [], [], [0x111101110000000, 0x11101111], [0x111101101000000, 0x11101111],
    [0x111101011000000, 0x11101111], [0x211100111000000, 0x11103111], [], [0x111001111000000,
    0x11101111], [0x110101111000000, 0x11101111], [0x101101111000000, 0x11101111],
    [0x11103111000000, 0x11103111], [], [0x111101111000000, 0x11101110], [0x111101111000000,
    0x11101101], [0x111101111000000, 0x11101011], [0x311103111000000, 0x11100111], [],
    [0x111101111000000, 0x32001111], [0x111101111000000, 0x30301111], [0x111101111000000,
    0x3301111], []],
   [[], [], [], [], [], [], [0x1101110000000, 0x100100101], [0x1101101000000, 0x100100101],
    [0x1101011000000, 0x100100101], [0x1100111000000, 0x300100101], [], [0x1001111000000,
    0x100100101], [0x101111000000, 0x100100101], [], [], [], [0x1101111000000, 0x100100100], [],
    [0x1101111000000, 0x100100001], [], [], [0x1101111000000, 0x300000101], [], [],
    [0x1103111000000, 0x300101]],
   [[], [], [], [], [], [], [0x10101110000000, 0x100100111], [0x10101101000000, 0x100100111],
    [0x10101011000000, 0x100100111], [0x10100111000000, 0x300100111], [], [0x10001111000000,
    0x100100111], [], [0x101111000000, 0x100100111], [], [], [0x10101111000000, 0x100100110],
    [0x10101111000000, 0x100100101], [0x10101111000000, 0x100100011], [], [], [0x10101111000000,
    0x300000111], [], [], [0x10103111000000, 0x300111]],
   [[], [], [], [], [], [], [0x100100110000000, 0x11001001], [0x100100101000000, 0x11001001],
    [0x100100011000000, 0x11001001], [], [], [0x100000111000000, 0x11001001], [], [],
    [0x100111000000, 0x11003001], [], [0x100100111000000, 0x11001000], [], [],
    [0x300100111000000, 0x11000001], [], [], [0x100100111000000, 0x30001001],
    [0x100100111000000, 0x3001001], []]]

/-- The algebra $579_{3013}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra579 : Representable (ComplexAlgebra ra579) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 3, 4]
    (FastRef.words [0x7f11def7c5041041, 0xd949d093d5e4494])
    ra579Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S4N0
