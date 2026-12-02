/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0424
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $424_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra424`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra424 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra424)⟩⟧ 0x10cdad0fa0c6419dff10cef7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $424_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra424Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x1000000000000, 0x10001000], [], [], [], [], [], [0x1000000,
    0x10001000], [], [], [], [], [], [], [0x1000001000000, 0x40000000], [], [], [],
    [0x1000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x1101011], [0x111101101000000, 0x1101011],
    [0x311103011000000, 0x1103011], [0x341100411000000, 0x1103011], [], [0x111001111000000,
    0x1101011], [0x110101111000000, 0x1101011], [0x301103111000000, 0x1103011],
    [0x41103411000000, 0x1103011], [], [0x111101111000000, 0x4403030], [0x111101111000000,
    0x4403003], [], [0x444404444000000, 0x4400044], [], [0x111101111000000, 0x1003033],
    [0x111101111000000, 0x103033], [], []],
   [[], [], [], [], [], [], [0x111101110000000, 0x1101011], [0x111101101000000, 0x1101011],
    [0x311103011000000, 0x1103011], [0x341100411000000, 0x1103011], [], [0x111001111000000,
    0x1101011], [0x110101111000000, 0x1101011], [0x301103111000000, 0x1103011],
    [0x41103411000000, 0x1103011], [], [0x111101111000000, 0x4403030], [0x111101111000000,
    0x4403003], [], [0x444404444000000, 0x4400044], [], [0x111101111000000, 0x1003033],
    [0x111101111000000, 0x103033], [], []],
   [[], [], [], [], [], [], [0x11100110000000, 0x10001100], [0x11100101000000, 0x10001100],
    [0x11100011000000, 0x10003100], [], [], [0x11000111000000, 0x10001100], [0x10100111000000,
    0x10001100], [0x1100111000000, 0x10003100], [], [], [], [], [0x11100111000000, 0x40003000],
    [0x41100411000000, 0x40000400], [], [], [], [0x11100111000000, 0x3300], []],
   [[], [], [], [], [], [], [0x1100010000000, 0x111101000], [0x1100001000000, 0x111101000], [],
    [], [], [0x1000011000000, 0x111101000], [0x100011000000, 0x111101000], [], [], [], [], [],
    [], [0x1100011000000, 0x444400000], [], [0x1100011000000, 0x111003000], [0x1100011000000,
    0x110103000], [0x1100011000000, 0x301103000], [0x1100011000000, 0x41103000]]]

/-- The algebra $424_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra424 : Representable (ComplexAlgebra ra424) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xff10cef7c5041041, 0x10cdad0fa0c6419d])
    ra424Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
