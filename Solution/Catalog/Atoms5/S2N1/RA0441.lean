/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0441
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $441_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra441`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra441 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra441)⟩⟧ 0x10fdad0fa1ce459dff12cef7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $441_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra441Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10001000], [], [], [], [], [], [], [0x1000001000000, 0x40000000], [], [], [],
    [0x1000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x11101011], [0x111101101000000, 0x11101011],
    [0x311103011000000, 0x11103011], [0x141100411000000, 0x41101011], [], [0x111001111000000,
    0x11101011], [0x110101111000000, 0x11101011], [0x301103111000000, 0x11103011],
    [0x41101411000000, 0x41101011], [], [0x111101111000000, 0x44401010], [0x111101111000000,
    0x44401001], [], [0x141101411000000, 0x44400011], [], [0x111101111000000, 0x11003033],
    [0x111101111000000, 0x10103033], [0x311103111000000, 0x1103033], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x11101011], [0x111101101000000, 0x11101011],
    [0x311103011000000, 0x11103011], [0x141100411000000, 0x41101011], [], [0x111001111000000,
    0x11101011], [0x110101111000000, 0x11101011], [0x301103111000000, 0x11103011],
    [0x41101411000000, 0x41101011], [], [0x111101111000000, 0x44401010], [0x111101111000000,
    0x44401001], [], [0x141101411000000, 0x44400011], [], [0x111101111000000, 0x11003033],
    [0x111101111000000, 0x10103033], [0x311103111000000, 0x1103033], []],
   [[], [], [], [], [], [], [0x11100110000000, 0x10001111], [0x11100101000000, 0x10001111],
    [0x11100011000000, 0x10003111], [], [], [0x11000111000000, 0x10001111], [0x10100111000000,
    0x10001111], [0x1100111000000, 0x10003111], [], [], [0x11100111000000, 0x40001110],
    [0x11100111000000, 0x40001101], [0x11100111000000, 0x40003011], [0x41100411000000,
    0x40000411], [], [], [], [0x11100111000000, 0x3333], []],
   [[], [], [], [], [], [], [0x101101010000000, 0x111101000], [0x101101001000000, 0x111101000],
    [], [0x101100011000000, 0x141101000], [], [0x101001011000000, 0x111101000],
    [0x100101011000000, 0x111101000], [], [0x1101011000000, 0x141101000], [], [], [], [],
    [0x101101011000000, 0x444400000], [], [0x101101011000000, 0x111003000], [0x101101011000000,
    0x110103000], [0x301103011000000, 0x301103000], [0x101101011000000, 0x41103000]]]

/-- The algebra $441_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra441 : Representable (ComplexAlgebra ra441) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xff12cef7c5041041, 0x10fdad0fa1ce459d])
    ra441Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
