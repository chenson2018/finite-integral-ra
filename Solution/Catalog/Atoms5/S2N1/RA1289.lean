/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1289
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1289_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1289`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1289 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1289)⟩⟧ 0x1effbd0ffbde47bd9c13dec6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1289_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1289Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x3000000000000, 0x30003000], [], [], [], [], [], [0x3000000,
    0x30003000], [], [], [], [], [], [], [0x1000001000000, 0x30000000], [], [], [],
    [0x1000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x330001100000000, 0x333303333], [], [0x330001001000000,
    0x333303333], [0x330000101000000, 0x333303333], [], [], [], [0x300003303000000,
    0x331103311], [0x30003303000000, 0x331103311], [], [0x110001101000000, 0x333303330],
    [0x110001103000000, 0x333303303], [0x110001101000000, 0x333303033], [0x110001101000000,
    0x333300333], [], [0x110001101000000, 0x333003333], [0x110001103000000, 0x330303333],
    [0x110001101000000, 0x303303333], [0x110001101000000, 0x33303333]],
   [[], [], [], [], [], [], [], [], [0x330001000000000, 0x333303333], [0x330000100000000,
    0x333303333], [], [], [], [0x300003300000000, 0x331103311], [0x30003300000000, 0x331103311],
    [], [0x110001100000000, 0x333303330], [0x110001100000000, 0x333303303], [0x110001100000000,
    0x333303033], [0x110001100000000, 0x333300333], [], [0x110001100000000, 0x333003333],
    [0x110001100000000, 0x330303333], [0x110001100000000, 0x303303333], [0x110001100000000,
    0x33303333]],
   [[], [], [], [], [], [], [0x333301130000000, 0x333303333], [0x333301103000000, 0x333303333],
    [0x333301011000000, 0x333303333], [0x333300111000000, 0x333303333], [], [0x333003333000000,
    0x333103331], [0x330303333000000, 0x333303333], [0x303303333000000, 0x331103311],
    [0x33303333000000, 0x331103311], [], [0x113101131000000, 0x333303330], [0x113301133000000,
    0x333303303], [0x111101111000000, 0x333303033], [0x111101111000000, 0x333300333], [],
    [0x113101131000000, 0x333003333], [0x113301133000000, 0x330303333], [0x111101111000000,
    0x303303333], [0x111101111000000, 0x33303333]],
   [[], [], [], [], [], [], [0x333301130000000, 0x333303333], [0x333301103000000, 0x333303333],
    [0x333301011000000, 0x333303333], [0x333300111000000, 0x333303333], [], [0x333003333000000,
    0x333103331], [0x330303333000000, 0x333303333], [0x303303333000000, 0x331103311],
    [0x33303333000000, 0x331103311], [], [0x113101131000000, 0x333303330], [0x113301133000000,
    0x333303303], [0x111101111000000, 0x333303033], [0x111101111000000, 0x333300333], [],
    [0x113101131000000, 0x333003333], [0x113301133000000, 0x330303333], [0x111101111000000,
    0x303303333], [0x111101111000000, 0x33303333]]]

/-- The algebra $1289_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1289 : Representable (ComplexAlgebra ra1289) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x9c13dec6c5041041, 0x1effbd0ffbde47bd])
    ra1289Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
